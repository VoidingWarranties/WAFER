#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Retry forest construction on fresh mutations of the real GDS stream."""
import os
from pathlib import Path
from struct import pack, unpack_from
from subprocess import PIPE, Popen, run
from sys import argv
from tempfile import TemporaryDirectory


def polygon(layer, data):
    return pack(">10H", 4, 2048, 6, 3330, layer, 6, 3586, data, 44, 4099)


def box(x, y, u, v):
    return (polygon(71, 20) + pack(">10i", x, y, u, y, u, v, x, v, x, y)
            + pack(">HH", 4, 4352))


def change(src, start, target):
    i = src.index(b"\x00\x0c\x19\x06ui_in[0]", start) + 10
    j = src.index(b"\x00\x0c\x19\x06ui_in[1]", start) + 10
    if target == "pin":
        swapped = bytearray(src)
        swapped[i], swapped[j] = src[j], src[i]
        return swapped
    if target == "interior":
        leaf = src.index(b"sky130_fd_sc_hd__nand2_2")
        rec = src.index(polygon(65, 20), leaf, src.index(b"\x00\x04\x07\x00", leaf))
        changed = bytearray(src)
        changed[rec + 31] ^= 1
        return changed
    if target == "bridge":
        return src[:start] + box(135700, 510800, 138460, 511000) + src[start:]
    if target == "via":
        pos = start - 1
        candidates = []
        while (pos := src.find(polygon(70, 44), pos+1)) >= 0:
            coords = unpack_from(">10i", src, pos+20)
            x = min(coords[::2])
            y = min(coords[1::2])
            if x in (135600, 138360) and y > 500000:
                candidates.append((y, pos))
        k = max(candidates)[1]
        return src[:k] + src[k+64:]
    raise ValueError(target)


def main(geo, pdk, spice, equiv):
    root = Path(geo)
    src = (root / "chip.gds").read_bytes()
    name = os.environ.get("ROUTE_TOP", "tt_um_wasm1_wafer").encode() + b"\0"
    start = src.index(b"\x00\x16\x06\x06" + name) + 4 + len(name)
    with TemporaryDirectory(dir=root) as tmp:
        dest = Path(tmp) / "test.gds"
        for fault, stage, diagnostic in [
            ("interior", "assembly", b"master identity"),
            ("pin", "assembly", b"pins=false"),
            ("via", "forest", b"open"),
            ("bridge", "forest", b"short"),
        ]:
            data = change(src, start, fault)
            if data == src:
                raise ValueError("empty mutation")
            dest.write_bytes(data)
            del data
            with Popen([root / "export", dest, pdk, spice, root / "forests", equiv],
                       stdout=PIPE, stderr=PIPE) as parse:
                tree = run([root / "forest"], stdin=parse.stdout, capture_output=True)
                log = parse.stderr.read()
                rc = parse.wait()
            detected = ((rc > 0 and diagnostic in log) if stage == "assembly"
                        else (rc == 0 and tree.returncode > 0 and diagnostic in tree.stderr))
            if not detected:
                raise SystemExit(f"{fault} failed at unexpected stage\n{log!r}\n{tree.stderr!r}")
            print(f"{fault} rejected by {stage} ({diagnostic.decode()})", flush=True)


if __name__ == "__main__":
    main(*argv[1:])
