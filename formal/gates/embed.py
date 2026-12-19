#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pack untrusted candidate data into kernel-readable primitive arrays."""
import sys
from pathlib import Path


def array(out, name, numbers):
    print(f"Definition {name} : PArray.array int := [|", file=out)
    for i in range(0, len(numbers), 32):
        print(";" if i else "", ";".join(map(str, numbers[i:i + 32])), file=out)
    print("| 0 |].", file=out)


def pack(*fields, width=21):
    if any(n < 0 or n >= 1 << width for n in fields) or len(fields) * width > 63:
        raise ValueError(fields)
    return sum(n << (width * i) for i, n in enumerate(fields))


def source(path, out):
    gates, results = [], []
    for line in path.read_text().splitlines():
        k, *args = line.split()
        if k == "g":
            gates.append(pack(*map(int, args)))
        elif k in ("o", "q"):
            results.append(int(args[-1]))
        elif k != "p":
            raise ValueError(line)
    array(out, "nodes", gates)
    array(out, "results", results)


if __name__ == "__main__":
    print("From Coq Require Import Uint63 PArray.\nLocal Open Scope uint63_scope.")
    source(Path(sys.argv[1]), sys.stdout)
