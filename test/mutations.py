#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Require a SAT counterexample for each fault in the generated RTL."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

# Each fault overrides one register update on a particular transition.
# Use semantic register names, never the emitter's numbered temporary wires.
# {next} denotes the original D input. Reset takes precedence in every case.
CASES = [
    ("protocol", "state",
     "state == 26 && op == 8'h28 && pages == 1 && aux == 0 && data[31:0] == 65534",
     "7'd6", "issued an i32.load across the last page"),
    ("transfer", "address", "state == 7 && uio_in[1:0] == 1",
     "address >> 7", "misaligned address byte"),
    ("encoding", "high_group", "state == 13 && group_count < 10 && op == 8'h41",
     "{6{high_group[4]}}", "wrong LEB sign bit"),
    ("control", "cp", "state == 35",
     "cp + data[49]", "lost loop label"),
    ("progress", "num_state", "num_state == 17 && num_count == 0",
     "5'd17", "lost end of bit count"),
    ("fast_numeric", "num_c", "num_state == 0 && start && op == 8'h73",
     "x | y", "XOR replaced with OR"),
    ("bitops", "num_hits", "num_state == 17 && num_count != 0 && op == 8'h69 && num_a[0]",
     "num_hits", "lost popcount increment"),
    ("muldiv", "num_c", "num_state == 22 && num_count > 1",
     "{next} ^ 64'd1", "inverted quotient bit"),
    ("trunc", "num_fault",
     "num_state == 14 && num_sign && num_a == 64'h8000000000000000 && op == 8'hb0",
     "2'd3", "rejected minus two to the 63rd"),
    ("fp_setup", "num_c",
     "num_state == 0 && start && op == 8'h94 && x[30:0] == 0 && y[30:0] == 0",
     "{32'b0, x[31] | y[31], 31'b0}", "wrong sign of zero"),
    ("integral", "num_a",
     "num_state == 12 && op == 8'h90 && num_ea == 60 && num_a[2:0] == 2",
     "{next} + 64'd4", "integer ties rounded up"),
    ("fp_steps", "num_b", "num_state == 7 && num_count > 1",
     "{next} ^ 64'd2", "corrupted square root remainder"),
    ("rounding", "num_a",
     "num_state == 10 && op == 8'ha0 && num_a[10:0] == 11'd512",
     "{next} + 64'd1024", "binary64 ties rounded up"),
]


def mutate(text, register, condition, faulty):
    # Match a complete nonblocking assignment, excluding expressions
    # that use the same register in a less-than-or-equal comparison.
    pattern = rf"(?m)^([ \t]+{re.escape(register)}\s*<=\s*)(\w+);$"

    def replace(match):
        target, original = match.groups()
        value = faulty.replace("{next}", original)
        return f"{target}rst_n && ({condition}) ? ({value}) : {original};"

    result, count = re.subn(pattern, replace, text)
    if count != 1:
        raise ValueError(f"Expected one update of {register}, found {count}")
    return result


def main():
    Path("build").mkdir(exist_ok=True)
    for name, register, condition, faulty, reason in CASES:
        source = Path("formal/rtl/numeric_test.v" if register.startswith("num_") else "src/sable.v")
        with TemporaryDirectory(dir="build") as directory:
            tmp = Path(directory)
            (tmp / source.parent).mkdir(parents=True)
            (tmp / source).write_text(mutate(source.read_text(), register, condition, faulty))
            (tmp / "test").mkdir()
            harness = Path("test") / name
            for suffix in (".v", ".ys"):
                path = harness.with_suffix(suffix)
                shutil.copyfile(path, tmp / path)
            result = subprocess.run(["yosys", harness.with_suffix(".ys")], cwd=tmp, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode == 0 or "SAT proof finished - model found: FAIL!" not in result.stdout:
                raise RuntimeError(f"{name}: expected a counterexample\n{result.stdout[-1500:]}")
            print("PASS", name, "detected", reason, flush=True)


if __name__ == "__main__":
    main()
