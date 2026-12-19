#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Quote bytes, without parsing Wasm or Verilog. Coq checks the entire input."""
from pathlib import Path
import sys

def string(data):
    if any(c != 10 and not 32 <= c < 127 for c in data):
        raise ValueError("non-ASCII in netlist")
    return '"' + data.decode("ascii").replace('"', '""') + '"'

path = Path(sys.argv[1])
mapped = (path / "mapped.v").read_bytes()
if mapped.count(b"__xor3_1") != 1:
    raise ValueError("expected one parity cell")
mutant = mapped.replace(b"__xor3_1", b"__xnor3_1")
(path / "mutant.v").write_bytes(mutant)
binary = (path / "add.wasm").read_bytes()
print("From Coq Require Import List String. Import ListNotations.")
print("Local Open Scope string_scope.")
print(f"Definition mapped_file : string := {string(mapped)}.")
print(f"Definition mutant_file : string := {string(mutant)}.")
print("Definition wasm_file : list nat := [" + ";".join(map(str, binary)) + "].")
