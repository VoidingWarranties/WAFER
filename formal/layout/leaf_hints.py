#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Propose forest certificates and a small device graph isomorphism per master."""
from collections import Counter, deque
from pathlib import Path
import sys

from evidence import header, include, payload


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def link(p, q):
    lo, hi, x, y, u, v = p
    a, b, i, j, k, l = q
    if hi < a or b < lo:
        return False
    dx = min(u, k) - max(x, i)
    dy = min(v, l) - max(y, j)
    if lo == hi and a == b:
        return dx >= 0 and dy >= 0 and dx + dy > 0
    return (lo == hi or a == b) and min(dx, dy) > 0


def forest(rs):
    edges = [[] for _ in rs]
    for i, r in enumerate(rs):
        for j in range(i):
            if link(r, rs[j]):
                edges[i].append(j)
                edges[j].append(i)
    parent = list(range(len(rs)))
    depth = [0] * len(rs)
    group = [-1] * len(rs)
    n = 0
    for i in range(len(rs)):
        if group[i] != -1:
            continue
        group[i] = n
        n += 1
        q = deque([i])
        while q:
            u = q.popleft()
            for v in edges[u]:
                if group[v] == -1:
                    group[v], parent[v], depth[v] = group[u], u, depth[u] + 1
                    q.append(v)
    return n, group, parent, depth


def canonical(ds, renaming):
    def rename(d):
        k, w, l, a, b, g = d
        a = renaming.get(a, -2)
        b = renaming.get(b, -2)
        if a > b and k != "d":
            a, b = b, a
        return k, w, l, a, b, renaming.get(g, -2) if g != -1 else -1
    return Counter(map(rename, ds))


def solve(nodes, parts, shapes, pins):
    """Match the partial colored graph, preserving multiplicities and polarity."""
    def search(fixed):
        rest = sorted(set(range(nodes)) - set(fixed))
        target = {i: i for i in fixed.values()}
        if canonical(parts, target) != canonical(shapes, fixed):
            return None
        if not rest:
            return fixed
        choices = []
        for i in rest:
            lhs = canonical(shapes, {**fixed, i: nodes})
            possible = [v for v in range(nodes) if v not in target and
                        lhs == canonical(parts, {**target, v: nodes})]
            if not possible:
                return None
            choices.append((len(possible), i, possible))
        _, i, possible = min(choices)
        for v in possible:
            result = search({**fixed, i: v})
            if result is not None:
                return result
        return None
    return search(pins)


def leaf(name, nodes, rs, labels, spec, layout):
    count, ids, parent, depth = forest(rs)
    require(count == len(nodes), (name, "components", count, len(nodes)))

    def sample(level, x, y):
        found = {idx for idx, (a, b, i, j, k, l) in zip(ids, rs)
                 if a == b == level and i <= x < k and j <= y < l}
        require(len(found) == 1, (name, "probe", level, x, y))
        return found.pop()

    pins = {}
    for pin, i, x, y in labels:
        a, b = sample(i, x, y), nodes.index(pin)
        require(pins.setdefault(a, b) == b, (name, "short at", pin))
    require(len(set(pins.values())) == len(pins), (name, "open terminal"))
    shapes = []
    for kind, w, l, *probes in layout:
        fields = [sample(*probes[i:i+3]) for i in range(0, len(probes), 3)]
        shapes.append((kind, w, l, fields[0], fields[1], fields[2] if len(fields) == 3 else -1))
    mapping = solve(count, spec, shapes, pins)
    require(mapping is not None, (name, "device mismatch"))
    return [p | ((mapping[g]+1) << 22) | (k << 45)
            for p, g, k in zip(parent, ids, depth)]


def main(path, root):
    root.mkdir(parents=True, exist_ok=True)
    cells, names = {}, []
    for line in path.read_text().splitlines():
        code, *args = line.split()
        if code == "c":
            name, *nodes = args
            rs, pins, spec, shapes = [], [], [], []
        elif code == "m":
            rs.append(tuple(map(int, args)))
        elif code in {"s", "d", "t"}:
            {"s": spec, "d": shapes, "t": pins}[code].append((args[0], *map(int, args[1:])))
        elif code == "end":
            if name not in cells:
                hints = leaf(name, nodes, rs, pins, spec, shapes)
                key = "cell" + str(len(cells))
                payload(root, key, hints)
                cells[name] = (key, len(rs), len(spec))
            names.append(cells[name][0])
        else:
            raise ValueError(line)
    print(f"{len(cells)} masters, {sum(c[1] for c in cells.values())} conductor rectangles, "
          f"{sum(c[2] for c in cells.values())} devices", file=sys.stderr)
    header(sys.stdout, arrays=False)
    print("From Sable Require Import Format.")
    include(sys.stdout, root, [c[0] for c in cells.values()])
    print("Definition hints := [" + ";".join(names) + "].")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
