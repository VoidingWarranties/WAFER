#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Retry device matching and forest construction on fresh mutations of the real GDS."""
import gzip
from pathlib import Path
from struct import pack
from subprocess import PIPE, Popen, run
from sys import argv, executable
from tempfile import TemporaryDirectory

from evidence import payload
from route import TOP, directory, masters


def polygon(layer, data):
    return pack(">10H", 4, 2048, 6, 3330, layer, 6, 3586, data, 44, 4099)


def box(x, y, u, v):
    return (polygon(50, 0) + pack(">10i", x, y, u, y, u, v, x, v, x, y)
            + pack(">HH", 4, 4352))


def change(src, start, target):
    if target == "pin":
        i = src.index(b"\x00\x0c\x19\x06ui_in[0]", start) + 10
        j = src.index(b"\x00\x0c\x19\x06ui_in[1]", start) + 10
        swapped = bytearray(src)
        swapped[i], swapped[j] = src[j], src[i]
        return bytes(swapped)
    if target == "interior":
        # Narrow the n-channel pair in a NAND2 by 5 nm.
        leaf = src.index(b"sg13cmos5l_nand2_1")
        body = src[leaf:src.index(b"\x00\x04\x07\x00", leaf)]
        active = polygon(1, 0) + pack(">10i", 300, 590, 300, 1330, 1620, 1330, 1620, 590, 300, 590)
        if body.count(active) != 1:
            raise ValueError("missing NAND2 active area")
        narrow = active.replace(pack(">i", 590), pack(">i", 595))
        return src[:leaf] + src[leaf:].replace(active, narrow, 1)
    if target == "template":
        # Change both copies of a via landing. Byte identity alone would miss this.
        k = src.index(polygon(30, 0), src.index(b"VIA_Via3_XY")) + 20
        return src[:k] + src[k:k+40].replace(pack(">i", 105), pack(">i", 100)) + src[k+40:]
    if target == "bridge":
        return src[:-8] + box(175680, 313200, 179520, 313400) + src[-8:]
    if target == "via":
        ref = (pack(">4H", 4, 2560, 16, 4614) + b"VIA_Via3_XY\0" +
               pack(">HHiiHH", 12, 4099, 179520, 306600, 4, 4352))
        k = src.index(ref, start)
        return src[:k] + src[k+len(ref):]
    raise ValueError(target)


def device_fault(root, cells, spice, tmp):
    with (tmp / "leaves").open("wb") as stream:
        run([root / "dump", cells, spice], stdout=stream, check=True)
    match = run([executable, Path(__file__).with_name("leaf_hints.py"),
                 tmp / "leaves", tmp / "forests"], capture_output=True)
    if match.returncode <= 0 or b"device mismatch" not in match.stderr:
        raise SystemExit(f"unexpected device match result {match.stderr!r}")
    print("NAND2 width change rejected by device matcher", flush=True)


def main(geo, pdk, spice, equiv):
    root = Path(geo)
    src = (root / "chip.gds").read_bytes()
    start = src.index(b"\x00\x16\x06\x06" + TOP + b"\0") + 5 + len(TOP)
    proposals = Path(__file__).with_name("placements.txt.gz")
    with TemporaryDirectory(dir=root) as tmp:
        tmp = Path(tmp)
        dest = tmp / "test.gds"
        cells = tmp / "masters.gds"
        swapped = tmp / "placements.gz"
        names = gzip.decompress(proposals.read_bytes()).splitlines()
        i, j = names.index(b"_21581_"), names.index(b"_21582_")
        names[i], names[j] = names[j], names[i]
        swapped.write_bytes(gzip.compress(b"\n".join(names)))
        for fault, stage, diagnostic in [
            ("interior", "assembly", b"master identity"),
            ("template", "assembly", b"via masters"),
            ("pin", "assembly", b"pins=false"),
            ("names", "forest", b"short"),
            ("via", "forest", b"open"),
            ("bridge", "forest", b"short"),
        ]:
            data = src if fault == "names" else change(src, start, fault)
            hints = swapped if fault == "names" else proposals
            if data == src and hints == proposals:
                raise ValueError("empty mutation")
            dest.write_bytes(data)
            offsets, spellings = directory(data, hints)
            payload(tmp, "offsets", offsets)
            payload(tmp, "spellings", spellings)
            lib = pdk
            if fault in {"template", "interior"}:
                cells.write_bytes(masters(data))
                if fault == "interior":
                    device_fault(root, cells, spice, tmp)
                else:
                    lib = cells
            with Popen([root / "export", dest, lib, spice, root / "forests", equiv],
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
