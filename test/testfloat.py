#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stream Berkeley TestFloat vectors into the actual Verilated numeric unit."""
import argparse
import os
import subprocess


def cases():
    for t, base, cmp in (("f32", 0x8b, 0x5b), ("f64", 0x99, 0x61)):
        for i, mode in enumerate(("rmax", "rmin", "rminMag", "rnear_even")):
            yield base+2+i, 1, t, mode, t+"_roundToInt"
        for i, op in enumerate(("sqrt", "add", "sub", "mul", "div")):
            yield base+6+i, 1 if i == 0 else 2, t, "rnear_even", t+"_"+op
        for i, op in ((0, "eq"), (2, "lt"), (4, "le")):
            yield cmp+i, 2, "bool", "rnear_even", t+"_"+op
        for i, integer in enumerate(("i32", "ui32", "i64", "ui64")):
            trunc = (0xa8 if i < 2 else 0xae) + (2 if t == "f64" else 0) + i % 2
            yield trunc, 1, "int", "rminMag", t+"_to_"+integer
            convert = (0xb2 if t == "f32" else 0xb7) + i
            yield convert, 1, t, "rnear_even", integer+"_to_"+t
    yield 0xb6, 1, "f32", "rnear_even", "f64_to_f32"
    yield 0xbb, 1, "f64", "rnear_even", "f32_to_f64"


def verify(level):
    generator = os.environ.get("TESTFLOAT_GEN", "testfloat_gen")
    total = 0
    for op, operands, ty, mode, function in cases():
        # Level 2 is quick for unary ops but can generate tens of millions
        # of records for a single binary operation. Keep those opt-in.
        depth = 2 if operands == 1 else level
        command = [generator, "-level", str(depth), "-seed", "1", "-"+mode, function]
        checker = ["build/num/Vwasm_numeric", "--testfloat", str(op), str(operands), ty]
        print(f"0x{op:02x} {function} {mode} level {depth}", end=" ", flush=True)
        with subprocess.Popen(command, stdout=subprocess.PIPE) as gen:
            run = subprocess.run(checker, stdin=gen.stdout, stdout=subprocess.PIPE, check=True)
        if gen.returncode:
            raise subprocess.CalledProcessError(gen.returncode, command)
        count = int(run.stdout)
        total += count
        print(f"PASS {count}", flush=True)
    print(f"PASS {total} Berkeley TestFloat vectors")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--level", type=int, choices=(1, 2), default=1)
    verify(p.parse_args().level)
