#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail closed on Netgen's hierarchical comparison, including leaf mismatches."""
from pathlib import Path
import json
import os
import re
import sys

TOP = os.environ.get("ROUTE_TOP", "tt_um_wasm1_wafer")
PINS = {"clk", "ena", "rst_n", "VPWR", "VGND"} | {
    f"{port}[{i}]" for port in ["ui_in", "uo_out", "uio_in", "uio_out", "uio_oe"]
    for i in range(8)
}

def check(rows, report):
    primitives = re.findall(r"^Circuit 1 cell (\S+) and Circuit 2 cell \1 are black boxes\.$",
                            report, re.MULTILINE)
    if not primitives or any(not n.startswith("sky130_fd_pr__") for n in primitives):
        raise ValueError(f"unexpected black boxes {primitives}")
    named = set()
    unnamed = 0
    for row in rows:
        left, right = row["pins"]
        if left != right or "(no pin)" in left:
            raise ValueError(f"pin mismatch in {row.get('name')}")
        if set(row) == {"pins"}:
            unnamed += 1
            continue
        name, ref = row["name"]
        if name != ref or name in named or (name != TOP and not name.startswith("sky130_fd_sc_hd__")):
            raise ValueError(f"unexpected cell pair {name}, {ref}")
        named.add(name)
        if row["badnets"] or row["badelements"] or row.get("properties"):
            raise ValueError(f"net, device or property mismatch in {name}")
        if row["nets"][0] != row["nets"][1] or sorted(row["devices"][0]) != sorted(row["devices"][1]):
            raise ValueError(f"counts differ for {name}")
        if name == TOP and (set(left) != PINS or len(left) != len(PINS)):
            raise ValueError("top-level pin coverage")
    if rows[-1]["name"] != [TOP, TOP] or unnamed != len(primitives) or len(named) < 2:
        raise ValueError("incomplete hierarchy")
    print(f"{len(named) - 1} matched named cell pairs plus top, {len(primitives)} device primitives")
    print(f"{rows[-1]['nets'][0]} top nets and {len(PINS)} top pins under the Netgen setup")

if __name__ == "__main__":
    folder = Path(sys.argv[1] if len(sys.argv) == 2 else ".")
    check(json.loads((folder / "stream.json").read_text()), (folder / "stream.rpt").read_text())
