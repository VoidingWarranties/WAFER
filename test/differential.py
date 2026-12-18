"""Compare stateful, generated Wasm programs against the WABT interpreter."""
# SPDX-License-Identifier: Apache-2.0
import argparse
from pathlib import Path
import random
import re
import subprocess
from run import Simulator
from sable import MVP


def generate(seed, count):
    rng = random.Random(seed)
    ops = ("add", "sub", "mul", "xor", "shl", "shr_s", "rotl", "rotr")

    def expr(depth):
        # Each subtree returns an i64. Keep floating inputs finite and
        # nonnegative to avoid NaN payload differences or truncation traps.
        if not depth:
            load = rng.choice(("load", "load8_s", "load16_u", "load32_s"))
            return rng.choice([
                f"(i64.const {rng.getrandbits(64)})",
                "(global.get $state)", "(local.get $x)",
                f"(i64.{load} offset={rng.randrange(8)} align=1 (i32.const {rng.randrange(64)}))"
            ])
        a = expr(depth-1)
        kind = rng.randrange(9)
        if kind == 0:
            return f"(i64.{rng.choice(('clz', 'ctz', 'popcnt'))} {a})"
        if kind == 1:
            return f"(i64.trunc_f64_u (f64.sqrt (f64.convert_i64_u {a})))"
        if kind == 2:
            return f"(i64.extend_i32_s (i32.wrap_i64 (i64.trunc_f32_u (f32.sqrt (f32.convert_i64_u {a})))))"
        b = expr(depth-1)
        if kind == 3:
            return f"(call_indirect (type $t) {a} {b} (i32.const {rng.randrange(8)}))"
        if kind == 4:
            op = rng.choice(("div_u", "rem_s", "rem_u"))
            return f"(i64.{op} {a} (i64.or {b} (i64.const 1)))"
        if kind == 5:
            return f"(if (result i64) (i64.lt_s (local.get $x) (global.get $state)) (then {a}) (else {b}))"
        if kind == 6:
            return f"(select {a} {b} (i64.gt_u (local.get $x) (global.get $state)))"
        return f"(i64.{rng.choice(ops)} {a} {b})"

    lines = ["(module", "(memory 1)", "(global $state (mut i64) (i64.const -1))",
             "(type $t (func (param i64 i64) (result i64)))", "(table 8 funcref)"]
    for op in ops:
        lines.append(f"(func ${op} (type $t) local.get 0 local.get 1 i64.{op})")
    lines.append("(elem (i32.const 0) " + " ".join("$"+op for op in ops) + ")")
    for i in range(count):
        addr = rng.randrange(64)
        lines.extend([
            f'(func (export "t{i}") (result i64) (local $x i64)',
            f'  (local.set $x {expr(4)})',
            f'  (i64.store align=1 (i32.const {addr}) {expr(4)})',
            f'  (global.set $state (i64.xor (local.get $x) (i64.load align=1 (i32.const {addr}))))',
            '  global.get $state)'
        ])
    return "\n".join(lines + [")"])


def run(seed, count):
    base = Path("build") / f"mixed-{seed}"
    wat, binary = base.with_suffix(".wat"), base.with_suffix(".wasm")
    wat.write_text(generate(seed, count))
    subprocess.run(["wat2wasm", *MVP, str(wat), "-o", str(binary)], check=True)
    # WABT runs exports in module order on one persistent instance. The
    # device sees the original binary and an independent fresh store.
    oracle = subprocess.check_output(
        ["wasm-interp", *MVP, str(binary), "--run-all-exports"], text=True)
    lines = oracle.splitlines()
    if len(lines) != count:
        raise AssertionError(oracle)
    sim = Simulator(seed=seed)
    module = sim.instantiate(binary)
    for i, line in enumerate(lines):
        m = re.fullmatch(rf"t{i}\(\) => i64:(\d+)", line)
        if not m:
            raise AssertionError(line)
        got = sim.invoke(module, f"t{i}")
        if got != int(m[1]):
            raise AssertionError(f"{wat} t{i} expected {m[1]}, received {got}")
    print(f"PASS {count} stateful exports, seed {seed}, {sim.cycles} clocks")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, default=62587)
    p.add_argument("--count", type=int, default=100)
    args = p.parse_args()
    run(args.seed, args.count)
