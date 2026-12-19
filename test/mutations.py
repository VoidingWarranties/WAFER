#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Negative controls for the proof suite. Run from the project root."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

# Each monitor should reject a specific mistake in a temporary copy.
CASES = [
    ("protocol", "project", "last_address[32:16] >= pages", "last_address[32:16] > pages", "missed memory boundary"),
    ("transfer", "project", "address <= address >> 8;", "address <= address >> 7;", "misaligned address byte"),
    ("encoding", "project", "signed_leb && groups[69]", "signed_leb && groups[68]", "wrong LEB sign bit"),
    ("control", "project", "if (data[48]) cp <=", "if (data[49]) cp <=", "lost loop label"),
    ("progress", "numeric", "COUNT: begin\n                if (count == 0",
     "COUNT: begin\n                if (1'b0", "lost end of bit count"),
    ("fast_numeric", "integer", "direct = x ^ y", "direct = x | y", "XOR replaced with OR"),
    ("bitops", "numeric", "ifn != 2 || a[0]", "ifn != 2 && a[0]", "lost popcount increment"),
    ("muldiv", "numeric", "{c[62:0],total[64]}", "{c[62:0],~total[64]}", "inverted quotient bit"),
    ("trunc", "numeric", "a[63] && (!sign || |a[62:0])", "a[63]", "rejected minus two to the 63rd"),
    ("fp_setup", "float", "zero(sx & y_sign)", "zero(sx | y_sign)", "wrong sign of zero"),
    ("integral", "numeric", "a[1] && (a[2] || a[0])", "a[1]", "integer ties rounded up"),
    ("fp_steps", "numeric", "{c[61:0],2'b01}", "{c[61:0],2'b11}", "wrong square root trial"),
    ("rounding", "numeric", "a[9] && (a[10] || |a[8:0])", "a[9]", "binary64 ties rounded up"),
]


def main():
    Path("build").mkdir(exist_ok=True)
    with TemporaryDirectory(dir="build") as directory:
        tmp = Path(directory)
        (tmp / "src").mkdir()
        (tmp / "test").mkdir()
        for name, unit, before, after, reason in CASES:
            for source in ("integer", "float", "numeric", "project"):
                src = Path("src") / (source + ".v")
                text = src.read_text()
                if source == unit:
                    if text.count(before) != 1:
                        raise ValueError("Update the mutation for " + name)
                    text = text.replace(before, after)
                (tmp / src).write_text(text)
            for suffix in (".v", ".ys"):
                path = Path("test") / (name + suffix)
                shutil.copyfile(path, tmp / path)
            result = subprocess.run(["yosys", str(Path("test") / (name + ".ys"))],
                                    cwd=tmp, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode == 0 or "SAT proof finished - model found: FAIL!" not in result.stdout:
                raise RuntimeError(f"{name}: expected a counterexample\n{result.stdout[-1500:]}")
            print("PASS", name, "detected", reason, flush=True)


if __name__ == "__main__":
    main()
