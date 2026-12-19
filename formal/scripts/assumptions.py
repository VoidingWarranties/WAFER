#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Audit explicit reports produced by Print Assumptions with the pinned coqc."""
import re
from pathlib import Path
import sys

manifest, report, count = sys.argv[1:]
reports, axioms = 0, set()
for line in Path(report).read_text().splitlines():
    if line in {"Axioms:", "Closed under the global context"}:
        reports += 1
    elif line and not line[0].isspace():
        name = line.split()[0]
        if not re.fullmatch(r"[\w.']+", name):
            raise SystemExit(f"unrecognized line in assumptions report {line!r}")
        # WasmCert also exports an int, so the same built-in is sometimes qualified.
        if name == "PrimInt63.int":
            name = "int"
        # Importing different Wasm/Kôika modules can qualify the same
        # Coq.Array.PArray primitives with the enclosing directory.
        if name.startswith("Array.PArray."):
            name = name.removeprefix("Array.")
        axioms.add(name)
if reports != int(count):
    raise SystemExit(f"expected {count} assumption reports, saw {reports}")
allowed = set(Path(manifest).read_text().splitlines())
if axioms != allowed:
    raise SystemExit(f"review required for changed assumptions {sorted(axioms ^ allowed)}")
print(f"{reports} theorem reports matched the reviewed set of {len(axioms)} assumptions")
