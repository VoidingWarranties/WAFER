#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the Tiny Tapeout GDS and OASIS pair with KLayout's Python package.

Run from the project directory with the layout ZIP extracted there,
or supply the tt_submission directory as the first argument.
"""
from collections import Counter
import json
from pathlib import Path
import re
import sys
import klayout.db as db


def load(p):
    layout = db.Layout()
    layout.read(str(p))
    top = layout.top_cell()
    if not top or top.name != p.stem:
        raise ValueError(f"Wrong top cell in {p}")
    return layout


def layers(layout):
    return {(inf.layer, inf.datatype): layout.find_layer(inf) for inf in layout.layer_infos()}


def labels(layout, index):
    # Compare the location and text of each label through the hierarchy.
    it = layout.top_cell().begin_shapes_rec(index)
    result = Counter()
    while not it.at_end():
        item = it.shape()
        if item.is_text():
            text = item.text.transformed(it.trans())
            result[(text.string, text.x, text.y)] += 1
        it.next()
    return result


def verify(directory, *, custom=False):
    gds, = directory.glob("*.gds")
    a = load(gds)
    b = load(gds.with_suffix(".oas"))
    lef = gds.with_suffix(".lef").read_text()
    macro = re.findall(r"^MACRO (\S+)", lef, re.M)
    if macro != [gds.stem]:
        raise ValueError("Wrong LEF macro")
    width, height = re.findall(r"^  SIZE ([0-9.]+) BY ([0-9.]+) ;", lef, re.M)[0]
    box = db.DBox(0, 0, float(width), float(height)).to_itype(a.dbu)
    if a.top_cell().bbox() != box or b.top_cell().bbox() != box:
        raise ValueError("LEF and layout boundaries differ")
    pdk = json.loads((directory / "pdk.json").read_text())["PDK"]
    # LibreLane sets TT_PDK. The custom_gds converter writes a bare OASIS.
    # Both must identify sky130A in pdk.json and any embedded tag must agree.
    tag = b.property("TT_PDK")
    if pdk != "sky130A" or a.dbu != b.dbu or (tag != pdk and not (custom and tag is None)):
        raise ValueError("Database unit or process mismatch")
    al, bl = layers(a), layers(b)
    if set(al) != set(bl):
        raise ValueError("Different layers")
    top = a.top_cell()
    dims = top.dbbox()
    print(f"KLayout {db.__version__}, {gds.stem}, {pdk}, DBU {a.dbu} um")
    print(f"Boundary {dims}, {a.cells()} GDS cells, {b.cells()} OASIS cells")
    # KLayout coalesces some coincident copies when writing OASIS.
    # Count that separately. Require each distinct (string, x, y) to be
    # present in both streams and never allow new or displaced labels.
    print("layer      GDS shapes   OASIS shapes   GDS text  OAS text  distinct    XOR regions")
    copies = 0
    for key in sorted(al):
        ra = db.Region(top.begin_shapes_rec(al[key]))
        rb = db.Region(b.top_cell().begin_shapes_rec(bl[key]))
        diff = ra ^ rb
        la, lb = labels(a, al[key]), labels(b, bl[key])
        na, nb = sum(la.values()), sum(lb.values())
        print(f"{key[0]:3d}/{key[1]:<4d} {ra.size():12d} {rb.size():14d} "
              f"{na:10d} {nb:9d} {len(la):9d} {diff.size():14d}", flush=True)
        if not diff.is_empty() or set(la) != set(lb) or lb - la:
            raise ValueError(f"Geometry or label mismatch on {key}")
        copies += na - nb
    print(f"OASIS omitted {copies} duplicate text copies at identical locations")
    print(f"PASS all {len(al)} layers have identical polygon coverage and distinct label positions")


if __name__ == "__main__":
    verify(Path(sys.argv[1] if len(sys.argv) > 1 else "tt_submission"))
