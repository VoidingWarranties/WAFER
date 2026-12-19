#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plot the actual wires and vias in the pinned release GDS using KLayout."""
import argparse
import hashlib
import json
from pathlib import Path

import klayout.lay as lay


LAYERS = [
    (67, 20, 0x1D314A),   # local interconnect
    (68, 20, 0x345B85),   # metal 1
    (69, 20, 0x329E9C),   # metal 2
    (70, 20, 0xF09E4B),   # metal 3
    (71, 20, 0xFFE39E),   # metal 4
    (68, 44, 0x94E8D2),   # vias
    (69, 44, 0xFCDB91),
    (70, 44, 0xFFFCF0),
    (71, 16, 0xFFFFFF),   # metal 4 pins
]


def render(output, width):
    manifest = json.loads(Path(__file__).with_name("route.json").read_text())
    member = f"tt_submission/{manifest['top']}.gds"
    gds = Path("build/rocq/release") / member
    if hashlib.sha256(gds.read_bytes()).hexdigest() != manifest["files"][member]:
        raise ValueError("unexpected GDS, check the release package")
    view = lay.LayoutView()
    view.load_layout(str(gds), False)
    cell = view.active_cellview().cell
    if cell.name != manifest["top"]:
        raise ValueError(f"unexpected top cell {cell.name}")
    box = cell.dbbox()
    view.max_hier()
    view.clear_layers()
    for layer, datatype, color in LAYERS:
        p = lay.LayerProperties()
        p.source = f"{layer}/{datatype}@1"
        p.dither_pattern = 0
        p.fill_color = p.frame_color = color
        view.insert_layer(view.end_layers(), p)
    view.set_config("background-color", "#0b1b2d")
    for key in ("grid-visible", "text-visible", "inst-visible"):
        view.set_config(key, "false")
    view.commit_config()
    height = round(width * box.height() / box.width())
    view.save_image_with_options(str(output), width, height, 1, 3, 0, box, False)
    print(f"{cell.name} {box} µm, {width} × {height} px")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=1200)
    parser.add_argument("output", type=Path, nargs="?", default=Path("build/wiring.png"))
    args = parser.parse_args()
    render(args.output, args.width)
