#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate tree programs and ordinary Rocq refinement proofs.

The kernel checks each result against its source constant, including
recursion, every case branch and the encoding of the return value.
The JSON is only an index for this proof-writing tool.
"""
from __future__ import annotations
import json
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import sys

ROOT = Path("build/rocq")
OUT = ROOT / "WAFER"


def immutable(t):
    return tuple(map(immutable, t)) if isinstance(t, list) else t


def unpack():
    with (ROOT / "terms.jsonl").open() as h:
        return {key: tuple(definition) for key, *definition in map(immutable, map(json.loads, h))}


DEFS = unpack()
with (ROOT / "math.jsonl").open() as math_terms:
    DEFS.update({k:tuple(v) for k,*v in map(immutable,map(json.loads,math_terms))})
with (ROOT / "search.jsonl").open() as search_terms:
    DEFS.update({k:tuple(v) for k,*v in map(immutable,map(json.loads,search_terms))})
with (ROOT / "combine.jsonl").open() as combine_terms:
    DEFS.update({k:tuple(v) for k,*v in map(immutable,map(json.loads,combine_terms))})
IND = {k: v for k, v in DEFS.items() if type(v[0]) is int}
DT = "Coq.Init.Datatypes."
NUM = "Coq.Numbers.BinNums."
EQ = "mathcomp.ssreflect.eqtype.Equality.sort"
BYTE = "Coq.Init.Byte.byte"
SCALARS = {f"Wasm.numerics.{k}": f"word_{k}" for k in ("i32", "i64", "f32", "f64")}
NAT = DT+"nat"
N = NUM+"N"
POS = NUM+"positive"
BOOL = DT+"bool"
PROD = DT+"prod"
LIST = DT+"list"
OPTION = DT+"option"
TREE = "WAFER.Sapling.Sapling.tree"


def short(k):
    return k.rsplit(".", 1)[-1]


def identifier(k):
    return k.replace(".", "_")


def code(k):
    return "code_" + identifier(k)


def ok(k):
    return "ok_" + identifier(k)


def kind(t):
    return t[0] if isinstance(t, tuple) else ""


def call(f, *args):
    return "(" + " ".join([f, *args]) + ")" if args or f.startswith("@") else f


def apply(f, *args):
    if not args:
        return f
    if kind(f) == "A":
        return (*f, *args)
    return ("A", f, *args)


def split(t):
    return (t[1], t[2:]) if kind(t) == "A" else (t, ())


def subst(t, vals, n=0):
    """Open a binder with closed arguments, innermost first."""
    if isinstance(t, int):
        return t if t <= n else vals[t-n-1]
    if not isinstance(t, tuple):
        return t
    if kind(t) in ("L", "D"):
        return (t[0], subst(t[1], vals, n), subst(t[2], vals, n+1))
    if kind(t) == "F":
        return ("F", t[1], subst(t[2], vals, n), subst(t[3], vals, n+1))
    if kind(t) == "B":
        return ("B", subst(t[1], vals, n), subst(t[2], vals, n), subst(t[3], vals, n+1))
    if kind(t) == "M":
        return ("M", t[1], (0, *(subst(e, vals, n) for e in t[2][1:])),
                subst(t[3], vals, n+1), subst(t[4], vals, n),
                *((k, subst(b, vals, n+k)) for k, b in t[5:]))
    if kind(t) == "K":
        return t
    if kind(t) == "A":
        return apply(*(subst(i, vals, n) for i in t[1:]))
    return t


def arrow(t, arg):
    assert kind(t) in ("D", "L"), t
    return subst(t[2], [arg])


def squash(t):
    head, args = split(t)
    while args and kind(head) == "L":
        head, args = arrow(head, args[0]), args[1:]
        head, more = split(head)
        args = more + args
    return apply(head, *args)


@cache
def shape(t):
    if kind(t) == "D":
        x, y = t[1], arrow(t, "?")
        return ("D", shape(x), shape(y))
    head, args = split(t)
    if head == EQ and len(args) == 1 and args[0] in SCALARS:
        return args[0]
    if head == EQ and len(args) == 1 and isinstance(args[0],str):
        if args[0].startswith("Wasm.datatypes_properties.") and args[0].endswith("_eqType"):
            return shape("Wasm.datatypes."+short(args[0]).removesuffix("_eqType"))
        if args[0] == "mathcomp.ssreflect.ssrnat.nat_eqType":
            return NAT
    if isinstance(head, str) and (head.startswith("$") or head in SCALARS):
        return t
    if head in IND:
        return apply(head, *map(shape, args))
    if head in DEFS:
        v = DEFS[head][-1]
        if v:
            return shape(squash(apply(v, *args)))
    raise ValueError("unknown semantic type " + str(t)[:500])


def vt(t):
    t = shape(t)
    if kind(t) == "D":
        return f"({vt(t[1])}->{vt(t[2])})"
    head, args = split(t)
    if head in SCALARS:
        return call(EQ, head)
    return call(head.lstrip("$"), *map(vt, args))


def enc_name(head):
    if head in SCALARS:
        return SCALARS[head]
    if head.startswith("$"):
        return "b" + head[1:]
    return "e_" + short(head) + ("_op" if head == "WAFER.ArithmeticRow.ArithmeticRow.row" else "")


def enc(t):
    head, args = split(shape(t))
    assert head != "D", t
    return call(enc_name(head), *map(enc, args))


def rep(t):
    t = shape(t)
    if kind(t) == "D":
        return call("funrep", rep(t[1]), rep(t[2]))
    return call("plain", enc(t))


def arrow_chain(ts, t):
    for x in reversed(ts):
        t = ("D", x, t)
    return t


def dispatch_name(k):
    return "choose_" + enc_name(k)


def fields(k, j, params):
    raw = IND[k][1+j][1]
    head = apply(k, *params)
    for t in params:
        raw = arrow(raw, t)
    ts = []
    while kind(raw) == "D":
        ts.append(shape(raw[1]))
        raw = arrow(raw, "?")
    assert shape(raw) == shape(head), raw
    return ts


def pair(xs, op="P", tip="T"):
    if not xs:
        return tip
    if len(xs) == 1:
        return xs[0]
    return call(op, xs[0], pair(xs[1:], op, tip))


def selector(k, i, n):
    if k == LIST or k == N:
        return "" if i == 0 else "1"
    if k == OPTION:
        return "" if i else "1"
    if k == POS:
        return ("11", "10", "")[i]
    if n <= 1:
        return ""
    return f"{i:0{(n-1).bit_length()}b}"


def format_data(k, j, xs, op="P", tip="T"):
    n = len(IND[k])-1
    data = pair(xs, op, tip)
    if k in (LIST, TREE):
        return data
    if k in (N, OPTION):
        return call(op, tip, data) if xs else tip
    if k == POS:
        return call(op, call(op, tip, tip) if j == 0 else tip, data) if xs else tip
    for c in reversed(selector(k, j, n)):
        data = call(op, tip if c == "0" else call(op, tip, tip), data)
    return data


def paths(k, j, n):
    tag = selector(k, j, len(IND[k])-1)
    prefix = ("r" if k in (N, POS, OPTION, NAT) else "" if k in (LIST,TREE) else "r"*len(tag))
    return [prefix+"r"*i+("l" if i+1 < n else "") for i in range(n)]


def go(p, path):
    for b in path:
        p = call("left" if b == "l" else "right", p)
    return p


def access(s, path):
    p = call("ask", s)
    for b in path:
        p = call("first" if b == "l" else "second", "_", "_", "_", p)
    return p


def decisions(k, n):
    if k in (N, LIST, NAT, TREE):
        return ("l", 0, 1)
    if k == OPTION:
        return ("l", 1, 0)
    if k == POS:
        return ("l", 2, ("ll", 1, 0))

    def rec(ids, pos):
        if len(ids) == 1:
            return ids[0]
        low = [i for i in ids if selector(k, i, n)[pos] == "0"]
        high = [i for i in ids if i not in low]
        if not high:
            return rec(low, pos+1)
        return ("l"+"r"*pos+"l", rec(low, pos+1), rec(high, pos+1))

    return rec(list(range(n)), 0)


def choose(d):
    if isinstance(d, int):
        return "q"+str(d)
    return call("test", go("env", d[0]), choose(d[1]), choose(d[2]))


def locate(d, i):
    if isinstance(d, int):
        return [] if d == i else None
    for child in d[1:]:
        path = locate(child, i)
        if path is not None:
            return [d[0]] + path
    return None


def tvs(n):
    return tuple(f"$X{i}" for i in range(n))


def compatible(params):
    return " ".join(f"{{{vt(t)}:Type}} ({enc(t)}:{vt(t)}->tree)" for t in params)


def join(xs):
    return " ".join(xs)


def symbols(c, n):
    return [f"{c}{i}" for i in range(n)]


def variables(ty):
    return [f"z{i}" for i in range(len(ty))]


def enc_type(k):
    if k == TREE:
        return "Definition e_tree (x:tree):=x."
    if k == LIST:
        # Keep the element codec outside the fixpoint so the kernel sees
        # the structural recursion through a list of nested instructions.
        return """Definition e_list {X:Type} (a:X->tree):list X->tree:=
  fix visit (xs:list X):tree:=match xs with []=>T|x::ys=>P (a x) (visit ys) end."""
    n, *cons = IND[k]
    params = tvs(n)
    encoders = join(f"{{{vt(t)}:Type}} ({enc(t)}:{vt(t)}->tree)" for t in params)
    T = apply(k, *params)
    recursive = False
    items = []
    for j, (name, _) in enumerate(cons):
        ts = fields(k, j, params)
        recursive |= any(t == k or t == apply(LIST,k) for t in ts)
        vs = variables(ts)
        pat = join(["@"+name] + ["_"]*n + vs)
        body = format_data(k, j, [call(enc(t), v) for t,v in zip(ts, vs)])
        items.append(f"  | {pat} => {body}")
    prefix = "Fixpoint" if recursive else "Definition"
    return "\n".join([f"{prefix} {enc_name(k)} {encoders} (v:{vt(T)}):tree:=match v with",
                      *items, "  end."])


def constructor(k, j):
    return "build_" + enc_name(k) + "_" + str(j)


def build(k, j):
    n, *cons = IND[k]
    params = tvs(n)
    T = apply(k, *params)
    ts = fields(k, j, params)
    vs, ps, hs = variables(ts), symbols("p", len(ts)), symbols("h", len(ts))
    inputs = [f"{{{v}:{vt(t)}}} {{{q}:tree}} ({h}:runs {rep(t)} {v} s {q})"
              for t,v,q,h in zip(ts,vs,ps,hs)]
    val = call("@"+cons[j][0], *map(vt, params), *vs)
    body = format_data(k, j, ps, "pair", "(lit T)")
    return "\n".join([
        f"Lemma {constructor(k,j)} {compatible(params)} (s:tree) {join(inputs)}:",
        f"  runs {rep(T)} {val} s {body}.", "Proof.",
        "  " + join(f"apply result in {h}." for h in hs),
        "  apply computed. repeat first [assumption | apply make | apply quote].",
        "Qed."])


def case(k, deep=False):
    n, *cons = IND[k]
    params = tvs(n)
    T = apply(k, *params)
    fs, qs, hs = [symbols(c, len(cons)) for c in "fqh"]
    branches, result, proofs = [], [], []
    d = decisions(k, len(cons))
    for j, ((name, _), f, q, h) in enumerate(zip(cons, fs, qs, hs)):
        ts = fields(k, j, params)
        vs = variables(ts)
        arrows = " -> ".join([*map(vt, ts), "Y"])
        val = call("@"+name, *map(vt, params), *vs)
        pat = join(["@"+name] + ["_"]*n + vs)
        quant = ("forall " + join(vs) + ",") if vs else ""
        if deep:
            quant += f"TreeFold.inside W {val} -> "
        branches.append(f" {{{f}:{arrows}}} {{{q}:tree}} ({h}:{quant}runs R {call(f,*vs)} (P ({enc(T)} {val}) s) {q})")
        result.append(f"  | {pat}=>{call(f,*vs)}")
        action = "refine (Vine.store E _)."
        for path in locate(d, j):
            expr = access("u", path)
            action += f"\n    match goal with |- runs _ _ ?u _ => refine (cause {expr} _) end."
        action += f"\n    exact {call(h, *(vs+['H'] if deep else vs))}."
        proofs.append(f"  - {action}")
    return "\n".join([
        f"Lemma {'nested_instruction' if deep else dispatch_name(k)} {compatible(params)} {{Y}} {{R:rep Y}} {{x s p}}",
        "{W} (H:TreeFold.inside W x)" if deep else "",
        f" (E:runs {rep(T)} x s p)", *branches,
        f" : runs R (match x with", *result, f"   end) s (bind p {choose(d)}).",
        "Proof.",
        "  apply result in E. destruct x as [" +
           " | ".join(join(variables(fields(k,j,params))) for j in range(len(cons))) + "].",
        *proofs, "Defined."])


def prelude(name, deps):
    return "\n".join(["(* SPDX-License-Identifier: Apache-2.0 *)",
                      "(* Generated by formal/compiler/translate.py. *)",
                      f"From WAFER Require Export {deps}.",
                      "From Coq Require Import List NArith ZArith.",
                      "Import Sapling Vine. Import ListNotations.", f"Module {name}."])


def module(name, text, deps="Vine"):
    lines = [prelude(name, deps), *text, "End "+name+".", "Export "+name+"."]
    path = OUT/(name+".v")
    buf = "\n".join(lines)+"\n"
    if not path.exists() or path.read_text() != buf:
        path.write_text(buf)


def layouts(keys):
    for k in keys:
        yield enc_type(k)
        for j in range(len(IND[k])-1):
            yield build(k, j)
        yield case(k)


INITIAL = [PROD, LIST, BOOL, OPTION, POS, N, NUM+"Z", DT+"comparison", DT+"unit"]
def base():
    module("TreeTypes", list(layouts(INITIAL)))


@dataclass
class Exp:
    program: str
    proof: str

    def __call__(self, arg):
        return Exp(call("app", self.program, arg.program), call("use", self.proof, arg.proof))


@dataclass
class Entry:
    path: str = ""
    typ: object = None
    name: str = ""
    hyp: str = ""
    params: int = 0
    recursion: str = ""
    const: str = ""
    child: str = ""


@dataclass(frozen=True)
class Scope:
    level: int = 0
    stack: tuple = ()

    def __getitem__(self, i):
        return self.stack[i-1]

    @property
    def env(self):
        return f"s{self.level}"

    def ty(self, t):
        return shape(subst(t, [x.const or "?" for x in self.stack]))

    def add(self, *items):
        return Scope(self.level, tuple(reversed(items)) + self.stack)

    def push(self, count, *items):
        return Scope(self.level+1,
                     tuple(reversed(items)) +
                     tuple(Entry(**{**vars(x), "path": "r"*count+x.path}) for x in self.stack))

    def types(self, params):
        return self.add(*(Entry(const=x) for x in params))

    def open_lam(self, t):
        name = f"x{self.level}"
        if kind(t) == "D":
            x = Entry("l", t, name, f"h{self.level}")
            binders = f"{name} t{self.level} {x.hyp}"
            value = f"t{self.level}"
        else:
            x = Entry("l", t, name)
            binders = name
            value = call(enc(t), name)
        return self.push(2, x), binders, value


def by_lam(scope, t, continuation):
    sub, binders, value = scope.open_lam(t)
    y = continuation(sub)
    q = f"q{scope.level}"
    key = "lam" if kind(t) == "D" else "lam_data"
    a = rep(t) if key == "lam" else enc(t)
    return Exp(call("abs", y.program),
               f"(let {q}:={y.program} in {key} {a} {scope.env} {q} "
               f"(fun {binders}=>let {sub.env}:=P {value} (P {q} {scope.env}) in\n {y.proof}))")


def variable(scope, x):
    q = access(scope.env, x.path)
    proof = call("get", x.hyp, q) if x.hyp else call("read", enc(x.typ), x.name, q)
    return Exp(go("env", x.path), proof)


def construct(k, j, params, s, args):
    p = format_data(k, j, [x.program for x in args], "pair", "(lit T)")
    if k == NAT:
        p = call("app",code(BINARY+"succ"),args[0].program) if j else "(lit T)"
    return Exp(p, call(constructor(k, j), *map(enc, params), s.env, *(x.proof for x in args)))


def partial(k, j, params, ts, scope, depth=0):
    if depth == len(ts):
        args = [variable(scope, scope[i]) for i in reversed(range(1, depth+1))]
        return construct(k, j, params, scope, args)
    return by_lam(scope, ts[depth], lambda sub: partial(k, j, params, ts, sub, depth+1))


def cases(scope, k, params, subject, bs, compile_expr, deep=False):
    proofs, branches = [], []
    for j, ((n, t), (ctor, _)) in enumerate(zip(bs, IND[k][1:], strict=True)):
        ts = fields(k, j, params)
        if len(ts) != n:
            raise ValueError("unsupported constructor " + ctor)
        names = [f"v{scope.level}_{i}" for i in range(n)]
        items = [Entry("l"+p, typ, x) for x, typ, p in zip(names, ts, paths(k, j, n))]
        if deep and j in (4,5):
            items[1].child = "children"
        elif deep and j == 6:
            items[1].child = "(proj1 children)"
            items[2].child = "(proj2 children)"
        sub = scope.push(1, *items)
        expr = compile_expr(sub, t)
        branches.append(expr.program)
        make = call("@"+ctor, *map(vt, params), *names)
        if deep:
            names.append("children")
        prefix = f"fun {join(names)}=>" if names else ""
        value = call(enc(apply(k,*params)),make)
        if k == NAT:
            value = call("P","T",call("e_nat",names[0])) if j else "T"
        proofs.append(f"({prefix}let {sub.env}:=P {value} {scope.env} in\n {expr.proof})")

    def decide(d):
        if isinstance(d, int):
            return branches[d]
        return call("test", go("env", d[0]), decide(d[1]), decide(d[2]))

    source = subject.program
    if k == NAT:
        source = call("app",code(MATH+"peel"),source)
    program = call("bind", source, decide(decisions(k, len(branches))))
    proof = call("nested_instruction" if deep else dispatch_name(k),
                 *(["sub"] if deep else list(map(enc, params))), subject.proof, *proofs)
    return Exp(program, proof)


def count_types(t):
    n = 0
    while kind(t) == "D" and t[1] == "*":
        n += 1
        t = t[2]
    return n


def spec(k):
    ty, v = DEFS[k]
    params = tvs(count_types(ty))
    for x in params:
        ty = arrow(ty, x)
    return params, shape(ty), v


def recursive(scope, x, args):
    n = 2 if x.recursion == "rec_fn" else int(x.recursion[-1])
    if len(args) != n:
        raise ValueError("unsaturated recursive call")
    q = access(scope.env, x.path)
    if x.recursion == "rec_fn":
        ih = "(fun t H=>IH _ t H _)"
    else:
        ih = call("IH", *(["_"] * n))
    e = go("env", x.path)
    for arg in args:
        e = call("app", e, arg.program)
    return Exp(e, call(x.recursion, q, *(a.proof for a in args), ih))


class Compile:
    """Turn a transparent constant into an evaluator expression and proof."""
    def __init__(self):
        self.done = set()
        self.parts = []

    def expr(self, scope, term):
        hd, args = split(term)
        if kind(hd) == "L":
            t = scope.ty(hd[1])
            val = by_lam(scope, t, lambda sub: self.expr(sub, hd[2]))
        elif kind(hd) == "M":
            k = hd[1]
            params = list(map(scope.ty, hd[2][1:]))
            val = cases(scope, k, params, self.expr(scope, hd[4]), hd[5:], self.expr)
        elif kind(hd) == "B":
            arg = self.expr(scope, hd[1])
            h = f"h{scope.level}"
            v = f"t{scope.level}"
            sub = scope.push(1, Entry("l", hyp=h))
            b = self.expr(sub, hd[3])
            val = Exp(call("bind", arg.program, b.program),
                      f"(letop {arg.proof} (fun {v} {h}=>let {sub.env}:=P {v} {scope.env} in\n {b.proof}))")
        elif kind(hd) == "K":
            k, j = hd[1:]
            n = IND[k][0]
            params = list(map(scope.ty, args[:n]))
            args = args[n:]
            ts = fields(k, j, params)
            if len(args) == len(ts):
                return construct(k,j,params,scope,[self.expr(scope,x) for x in args])
            val = partial(k,j,params,ts,scope)
        elif isinstance(hd, str):
            n = count_types(DEFS[hd][0])
            params = list(map(scope.ty, args[:n]))
            assert len(params) == n
            self.include(hd)
            val = Exp(code(hd), call(ok(hd), *map(enc, params), scope.env))
            args = args[n:]
        elif isinstance(hd, int):
            x = scope[hd]
            if x.recursion:
                n = 2 if x.recursion == "rec_fn" else int(x.recursion[-1])
                vals = [self.expr(scope, v) for v in args[x.params:x.params+n]]
                val = recursive(scope, x, vals)
                args = args[x.params+n:]
            else:
                val = variable(scope, x)
        else:
            raise ValueError(f"unsupported expression {str(hd)[:250]}")
        for arg in args:
            val = val(self.expr(scope, arg))
        return val

    def definition(self, k):
        params, ty, term = spec(k)
        source = call("@"+k, *map(vt, params))
        scope = Scope()
        n = 0
        while kind(term) == "L" and term[1] == "*":
            scope = scope.types([params[n]])
            n += 1
            term = term[2]

        prefix = []
        while kind(term) == "L":
            t = scope.ty(term[1])
            scope, binders, value = scope.open_lam(t)
            lemma = "lam" if kind(t) == "D" else "lam_data"
            prefix.append(f"  refine ({lemma} _ _ _ _). intros {binders}.")
            prefix.append(f"  match goal with |- runs _ _ ?u _ => set ({scope.env}:=u) end.")
            term = term[2]
        lambdas = scope.level
        fix = kind(term) == "F"
        if fix:
            karg = term[1] - (len(params)-n)
            entry = Entry(params=len(params)-n)
            sub = scope.add(entry).types(params[n:])
            term = term[3]
            for _ in params[n:]:
                term = term[2]
            args, ts = [], []
            for i in range(karg+1):
                assert kind(term) == "L"
                t = sub.ty(term[1])
                sub, binders, _v = sub.open_lam(t)
                ts.append(t)
                args.append(binders)
                term = term[2]
            if karg == 0:
                intro, rec = "lam_data _ _ _", "rec1"
            elif karg == 1 and kind(ts[0]) == "D":
                intro, rec = "curry_fn", "rec_fn"
            elif karg in (1, 2):
                intro, rec = f"curry{karg+1}", f"rec{karg+1}"
            else:
                raise ValueError(f"unsupported fixpoint {k}")
            scope = sub
            self_entry = scope[karg+2+entry.params]
            self_entry.recursion = rec
            self_entry.path = "r"*(2*karg+1 if karg else 1)
            if k == TYPECHECK:
                assert kind(term) == "B" and args == ["x0","x1","x2"]
                term = term[3]
                scope = scope.add(Entry(const="#block"))
                prefix.append("  refine (curry3 _). apply TreeFold.induct. intros x2 sub x0 x1.")
            else:
                prefix.append(f"  refine ({intro} _). fix IH {len(join(args).split())}. intros {join(args)}.")
            prefix.append(f"  match goal with |- runs _ _ ?u _ => set ({scope.env}:=u) end.")
            lambdas += karg+1
        expr = self.expr(scope, term)
        body = expr.program
        for _ in range(lambdas):
            body = call("abs", body)
        finish = f"  destruct {args[-1]};exact Q." if fix else "  exact Q."
        return "\n".join([
            f"Definition {code(k)} : tree := {body}.",
            f"Lemma {ok(k)} {compatible(params)} (s0:tree):",
            f"  runs {rep(ty)} {source} s0 {code(k)}.", "Proof.", *prefix,
            f"  pose proof {expr.proof} as Q.", finish, "Qed."])

    def include(self, k):
        if k in self.done:
            return
        self.done.add(k)
        try:
            self.parts.append(self.definition(k))
        except Exception as e:
            e.add_note(k)
            raise

    def produce(self, name, keys, deps="TreeTypes VineFix"):
        self.parts.clear()
        for k in keys:
            self.include(k)
        module(name, ["Import Sapling Vine VineFix.", *self.parts], deps)


PEANO = "Coq.PArith.BinPosDef.Pos."
BINARY = "Coq.NArith.BinNatDef.N."
LIB = "Coq.Lists.List."


MATH = "WAFER.TreeMath.TreeMath."
ZED = "Coq.ZArith.BinIntDef.Z."
PARTS = {PEANO+"add": (MATH+"sum", "TreeMath.addition"),
         "WAFER.Journal.Journal.Events.merge": ("WAFER.TreeCombine.TreeCombine.merge","TreeOrder.merge"),
         BINARY+"sub": (MATH+"subtract", "TreeMath.subtraction")}


def transport(k, alt, lemma):
    p, ty, _ = spec(k)
    assert not p
    return f"""Definition {code(k)}:={code(alt)}.
Lemma {ok(k)} (s:tree): runs {rep(ty)} (@{k}) s {code(k)}.
Proof.
  apply (Vine.transport2 _ _ _ _ _ _ _ {lemma}).
  exact ({ok(alt)} s).
Qed."""


class Library(Compile):
    def definition(self, k):
        if k in PARTS:
            alt, lemma = PARTS[k]
            self.include(alt)
            return transport(k, alt, lemma)
        params,ty,_=spec(k)
        if not params and kind(ty) != "D":
            return (f"Definition {code(k)} := lit ({enc(ty)} {k}).\n"
                    f"Lemma {ok(k)} s: runs {rep(ty)} {k} s {code(k)}.\n"
                    "Proof. apply lit_at. Qed.")
        return super().definition(k)


def numeric(c):
    keys = [MATH+s for s in ("sum", "subtract", "peel", "octet", "bits32", "bits64")]
    keys += [BINARY+s for s in ("sub", "eqb", "add", "mul", "div", "modulo", "pow", "succ", "ltb", "leb")]
    keys += [ZED+s for s in ("add", "sub", "mul", "pow", "ltb", "leb")]
    c.produce("TreeBinary", keys, "TreeTypes VineFix TreeMath")


READER = "WAFER.Reader.Reader."
UTF = "WAFER.Utf8.Utf8."
CONSUME = "WAFER.Consumption.Consumption."
CURSOR = READER+"cursor"
BYTEOPS = "Coq.Strings.Byte."


def reader(c):
    keys = [DT+k for k in ("andb", "orb", "negb", "fst", "snd", "app", "length")]
    keys += [LIB+k for k in ("map", "flat_map", "combine", "rev", "hd_error", "repeat", "nth_error", "fold_left", "find")]
    keys += [k for k in DEFS if k.startswith((READER, UTF, CONSUME)) and k not in (READER+"read",CURSOR)]
    c.done.update(BINARY+k for k in ("of_nat", "to_nat"))
    c.done.update(BYTEOPS+k for k in ("of_N", "to_N"))
    c.parts.clear()
    for k in keys:
        c.include(k)
    module("TreeReader", ["Import Sapling Vine VineFix.", *layouts([CURSOR]), *c.parts], "TreeIndex Request")


WINT = "Wasm.numerics.Wasm_int.Int"
CINT = "compcert.lib.Integers.Int"
CFLOAT = "compcert.lib.Floats.Float"
ZERO = "WAFER.Initializer.Initializer.zero"
TYPES = [k for k in IND if k.startswith(("Wasm.datatypes.", "Wasm.type_checker.", "WAFER."))
         and k not in (CURSOR,TREE)]


def word_proofs(c):
    def lemma(k, p, ty, proof):
        c.done.add(k)
        return f"""Definition {code(k)}:tree:={p}.
Lemma {ok(k)} (s:tree): runs {ty} (@{k}) s {code(k)}.
Proof. {proof} Qed."""

    yield lemma(ZERO, "(lit T)", "(plain word_i32)", "apply computed. exact (quote _ _).")
    for width in ["32", "64"]:
        i = "word_i"+width
        j = "word_c"+width
        f = "word_f"+width
        for key, e in [(WINT+width, i), (CINT+("64" if width == "64" else ""), j)]:
            program = code(MATH+"bits"+width)
            yield lemma(key+".repr", program, f"(funrep (plain e_Z) (plain {e}))",
                f"""eapply (convert e_Z e_N e_Z {e} (TreeMath.bits{width}) _ (fun z=>z));
   [reflexivity| |exact ({ok(MATH+"bits"+width)} s)].
  intro x. unfold {e}. now rewrite {key}.unsigned_repr_eq.""")
            for func in ["unsigned", "intval"]:
                yield lemma(key+"."+func, code(ZED+"of_N"), f"(funrep (plain {e}) (plain e_Z))",
                    f"""eapply (convert e_N e_Z {e} e_Z Z.of_N _ (fun x=>Z.to_N ({key}.unsigned x)));
   [reflexivity| |exact ({ok(ZED+"of_N")} s)].
  intro x. rewrite Z2N.id by apply {key}.unsigned_range. reflexivity.""")
        key = CFLOAT+("32" if width == "32" else "")
        yield lemma(key+".of_bits", "identity", f"(funrep (plain {j}) (plain {f}))",
                    f"apply same;intro x. unfold {f}. now rewrite {key}.to_of_bits.")
        yield lemma(key+".to_bits", "identity", f"(funrep (plain {f}) (plain {j}))",
                    "now apply same.")


def words(c):
    defs = ["Import Sapling Vine VineFix."]
    for w in ["32", "64"]:
        i = WINT+w
        j = CINT+("64" if w == "64" else "")
        f = CFLOAT+("32" if w == "32" else "")
        defs.extend([f"Definition word_i{w} x:=e_N (Z.to_N ({i}.unsigned x)).",
                     f"Definition word_c{w} x:=e_N (Z.to_N ({j}.unsigned x)).",
                     f"Definition word_f{w} x:=word_c{w} ({f}.to_bits x)."])
    module("TreeWords", [*defs, *word_proofs(c)], "TreeReader")


def ordered_types():
    done = set()
    result = []

    def include(t):
        head, args = split(shape(t))
        for a in args:
            include(a)
        if head not in TYPES or head in done:
            return
        done.add(head)
        for j in range(len(IND[head])-1):
            for a in fields(head, j, ()):
                include(a)
        result.append(head)

    for k in TYPES:
        include(k)
    return result


def data_layouts(c):
    keys = ordered_types()
    assert len(set(map(enc_name,keys))) == len(keys)
    module("TreeData", ["Import Sapling Vine VineFix.", *layouts(keys)], "TreeWords")


SEARCH = "WAFER.TreeSearch.TreeSearch."


def generic(c):
    c.parts.clear()
    for key in ("same", "distinct", "index"):
        c.include(SEARCH+key)
    module("TreeGeneric", ["Import Sapling Vine VineFix.", *layouts([TREE]), *c.parts], "TreeSearch TreeIndex")


KEYS = "WAFER.TypeKeys.TypeKeys."
EQOP = "mathcomp.ssreflect.eqtype.eq_op"
NAMES = "WAFER.Mvp.Mvp.names_equal"
LABEL = "WAFER.Catalog.Catalog.same"
SB = "Coq.Init.Specif.sumbool"
GRAMMAR = ["WAFER.Expression.Expression.expr","WAFER.CatalogBytes.CatalogBytes.decode","WAFER.Declarations.Declarations.body"]
PARSE = "WAFER.Binary.Binary.decode"
VALIDATE = "WAFER.Mvp.Mvp.examine"
TYPECHECK = "Wasm.type_checker.check_single"
COMPLETE = "WAFER.Request.Request.prepare"
BI = "Wasm.datatypes.basic_instruction"
AGREE = "Wasm.type_checker.c_types_agree"


def comparable(t):
    head, args = split(t)
    atomic = {
        "nat_eqType": ("e_nat", "nat"),
        "value_type_eqType": ("e_value_type", "vt"),
        "mutability_eqType": ("e_mutability", "mut"),
        "function_type_eqType": ("e_function_type", "function"),
        "checker_type_eqType": ("e_checker_type", "stack"),
        "sx_eqType": ("e_sx", "sign"),
        "memory_type_eqType": ("e_limits", "limit"),
    }
    if args:
        child, codec, inj = comparable(args[0])
        type_fn, lift = {"seq_eqType": ("e_list","sequence"), "option_eqType": ("e_option","optional")}[short(head)]
        return call(head, child), call(type_fn,codec),call("TreeCompare."+lift, "_", inj)
    e, law = atomic[short(head)]
    return head, e, "TreeCompare."+law


def comp_expr(scope, term):
    g, args = split(term)
    if g == EQOP:
        ty, encoder, inj = comparable(args[0])
        return Exp("TreeCompare.compare", call("@TreeCompare.reflect", ty, encoder, inj, scope.env)), args[1:]
    if g in (KEYS+"rank", LIB+"nodup") and len(args) >= 2 and args[1] == KEYS+"dec":
        name, proof = ("rank", "ranking") if g == KEYS+"rank" else ("dedup", "nodups")
        return Exp("TreeCompare."+name, call("TreeCompare."+proof,"e_function_type",
                                                "TreeCompare.function",args[1],scope.env)), args[2:]
    if g == LIB+"in_dec" and args[1] == NAMES:
        return Exp("TreeCompare.member", call("TreeCompare.membership","TreeCompare.names",
            "(TreeCompare.sequence _ TreeCompare.byte)",NAMES,scope.env)), args[2:]
    if g == LIB+"list_eq_dec" and args[:2] == (N, "Coq.NArith.BinNat.N.eq_dec"):
        dec = call("@"+g, N, args[1])
        return Exp("TreeCompare.compare",call("TreeCompare.equality","(TreeCompare.sequence _ TreeCompare.number)",
                                             dec,scope.env)), args[2:]
    if g == LABEL:
        return Exp("TreeCompare.compare",call("TreeCompare.equality","TreeCompare.label",g,scope.env)), args
    return None


class Validator(Library):
    def block(self, scope, args):
        context, elements, ty = args
        child = scope[elements].child
        assert child
        tag, (ps, rs) = split(ty)
        assert tag == ("K", "Wasm.datatypes.function_type", 0)
        x = next(e for e in scope.stack if e.recursion == "rec3")
        cs = self.expr(scope,context)
        es = self.expr(scope,elements)
        ts = self.expr(scope,apply(("K", "Wasm.type_checker.checker_type", 1),ps))
        func = call("app",go("env",x.path),cs.program)
        it = call("app",call("app",call("app",code(LIB+"fold_left"),func),es.program),ts.program)
        pr = call("TreeFold.apply_list",child,access(scope.env,x.path),cs.proof,es.proof,ts.proof)
        return self.expr(scope,AGREE)(Exp(it,pr))(self.expr(scope,rs))

    def expr(self, scope, term):
        hd, args = split(term)
        if isinstance(hd,int) and scope[hd].const == "#block":
            return self.block(scope,args)
        if kind(hd) == "M" and hd[1] == BI and any(e.const == "#block" for e in scope.stack):
            val = cases(scope, BI, (), self.expr(scope,hd[4]), hd[5:], self.expr, deep=True)
        elif kind(hd) == "M" and hd[1] == SB:
            condition = self.expr(scope,hd[4])
            yes,no = (self.expr(scope.add(Entry(const="?")),arm) for n,arm in hd[5:] if n == 1)
            val = Exp(call("test",call("left",condition.program),yes.program,no.program),
                      call("TreeCompare.choose",condition.proof,yes.proof,no.proof))
        elif (pairing := comp_expr(scope,term)) is not None:
            val, args = pairing
        else:
            return super().expr(scope,term)
        for v in args:
            val = val(self.expr(scope,v))
        return val


def frontend(c):
    numeric(c)
    reader(c)
    words(c)
    data_layouts(c)
    generic(c)
    c.produce("TreeGrammar", GRAMMAR, "TreeData")
    c.produce("TreeParse", [PARSE], "TreeGrammar TreeCompare")
    return c


def typing(c):
    c.parts.clear()
    c.include(TYPECHECK)
    module("TreeCheck", ["Import Sapling Vine VineFix.", case(BI, deep=True), *c.parts], "TreeParse TreeFold")
    c.produce("TreeValid", [VALIDATE], "TreeCheck")
    return c


def all_parts():
    base()
    c = typing(frontend(Validator()))
    c.produce("TreeEmit", [COMPLETE], "TreeValid TreeOrder")
    return c


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run with Python assertions enabled")
    program = all_parts()
    print(f"Generated programs and refinement proofs for {len(program.done)} definitions")
