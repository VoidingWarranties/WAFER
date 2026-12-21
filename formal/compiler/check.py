#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the evaluator source, proof literals and runtime files."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from wafer import MVP, validate
from treeboot import EVALUATOR, PROGRAM, frozen


def check():
    actual = frozen("eval.wasm", EVALUATOR)
    validate(actual)
    with tempfile.TemporaryDirectory() as d:
        output = Path(d) / "eval.wasm"
        subprocess.run(["wat2wasm", *MVP, "boot/eval.wat", "-o", output], check=True)
        if output.read_bytes() != actual:
            raise ValueError("Wasm evaluator changed")
    proof = Path("formal/theories/TreeWasm.v").read_text()
    data = re.findall(r"Definition binary:list N:=\[([\s;0-9]+)\]\.", proof)
    if len(data) != 1 or bytes(map(int, data[0].split(";"))) != actual:
        raise ValueError("TreeWasm.binary differs from boot/eval.wasm")
    rom = frozen("prepare.rom", PROGRAM)
    if not rom or len(rom) % 8:
        raise ValueError("incorrect ROM length")
    print(f"Matched {len(actual)} evaluator bytes and {len(rom)} ROM bytes")


if __name__ == "__main__":
    check()
