"""Literal embedding only. The Rocq checker decodes the Wasm independently."""
# SPDX-License-Identifier: Apache-2.0
from hashlib import sha256
import json
from pathlib import Path
from boot import IMAGE, ROM


def terms(xs):
    return "[" + ";".join(map(str, xs)) + "]"


raw = (ROM / "prepare.wasm").read_bytes()
desc = (ROM / "prepare.json").read_bytes()
m = json.loads(desc)
if (sha256(desc).hexdigest() != IMAGE or m["version"] != 1 or
        sha256(raw).hexdigest() != m["sha256"]):
    raise SystemExit("unreviewed ROM or bytecode")

rows = []
for params, results in m["types"]:
    p, r = bytes.fromhex(params), bytes.fromhex(results)
    rows.append([1, len(p), *p, *r])
rows.extend([2, *f] for f in m["functions"])
rows.extend([[3, *m["table"]], [4, *m["memory"]]])
rows.extend([5, *g] for g in m["globals"])
rows += [[6, 2, 0, *b"memory"], [6, 0, m["entry"], *b"prepare"]]
for port in ("report", "catalog", "candidate", "journal"):
    rows.append([6, 3, m["ports"][port], *port.encode("ascii")])
rows.append([7, 0, m["data"][0], *bytes.fromhex(m["data"][1])])
rows.extend([8, *block] for block in m["blocks"])

print("From Coq Require Import List NArith. Import ListNotations. Open Scope N_scope.")
print("Definition boot_bytes : list N := concat [")
print(";\n".join(terms(raw[i:i+64]) for i in range(0, len(raw), 64)), "].")
print("Definition boot_descriptor : list (list N) := [")
print(";\n".join(map(terms, rows)), "].")
