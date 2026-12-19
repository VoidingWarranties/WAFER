# SPDX-License-Identifier: Apache-2.0
"""Emit the guard's 128-entry control ROM, then check the exact packed bits."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from boot import IMAGE, PORTS, ROM

root = Path("build/rocq")
cmd = """From Coq Require Import List.
From Sable Require Import Handoff.
Import ListNotations.
Set Printing Width 2000.
Eval vm_compute in Handoff.table.
"""
out = subprocess.run(["coqtop", "-quiet", "-Q", str(root / "Sable"), "Sable"],
                     input=cmd, text=True, check=True, capture_output=True)
match = re.search(r"= \[([0-9;\s]+)\]\s*: list nat", out.stdout)
if not match:
    raise SystemExit(out.stderr)
rows = list(map(int, match[1].split(";")))
if len(rows) != 128 or max(rows) > 15:
    raise SystemExit("invalid control ROM")
literal = f"{sum(x << (4*i) for i, x in enumerate(rows)):0128x}"
desc = (ROM / "prepare.json").read_bytes()
m = json.loads(desc)
raw = (ROM / "prepare.wasm").read_bytes()
if sha256(desc).hexdigest() != IMAGE or sha256(raw).hexdigest() != m["sha256"]:
    raise SystemExit("unreviewed boot")
if [i for i, (_, mut, _) in enumerate(m["globals"]) if mut] != [0]:
    raise SystemExit("only the private stack pointer may be mutable")
spans = [(m["ports"][key], m["ports"][key]+PORTS[key]) for key in ("candidate", "catalog")]
if spans[0][1] != spans[1][0]:
    raise SystemExit("boot snapshots must be adjacent")

(root / "guard_table.vh").write_text(f"""// SPDX-License-Identifier: Apache-2.0
// Generated from Handoff.table and the checked ROM descriptors.
localparam [511:0] NEXT_PHASE = 512'h{literal};
localparam [32:0] BOOT_CODE = 33'd{len(raw)};
localparam [32:0] BOOT_SIZE = 33'd{65536*m['memory'][0]};
localparam [32:0] SNAPSHOT_BASE = 33'd{spans[0][0]};
localparam [32:0] SNAPSHOT_LIMIT = 33'd{spans[1][1]};
localparam [31:0] BOOT_GLOBALS = 32'd{len(m['globals'])};
localparam [31:0] BOOT_FUNCTIONS = 32'd{len(m['functions'])};
""")
(root / "Sable/GuardBits.v").write_text(f"""From Coq Require Import NArith.
From Sable Require Import Handoff.
Import Handoff.
Definition lut := 0x{literal}%N.
Definition select (i:nat) := N.land (N.shiftr lut (4*N.of_nat i)) 15.
Theorem selected p e : select (8 * key p + arg e) = N.of_nat (key (next p e)).
Proof. destruct p,e; vm_compute; reflexivity. Qed.
Definition all_safe := List.forallb
    (fun n => N.eqb (select n) (N.of_nat (key Aborted))) (List.seq 96 32).
Theorem invalid_safe : all_safe = true.
Proof. vm_compute. reflexivity. Qed.
""")
