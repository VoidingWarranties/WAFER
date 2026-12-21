#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare two WAFER builds while ignoring only file creation timestamps."""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import struct

TOP = "tt_um_wasm1_wafer"
RC = ("min", "nom", "max")
PVT = ("ff_n40C_1v95", "tt_025C_1v80", "ss_100C_1v60")


def files():
    for folder in ("def", "sdc", "gds", "lef", "nl", "pnl"):
        ext = folder + ".v" if folder in ("nl", "pnl") else folder
        yield f"{folder}/{TOP}.{ext}"
    for rc in RC:
        yield f"spef/{rc}/{TOP}.{rc}.spef"
    for rc, pvt in product(RC, PVT):
        name = f"{rc}_{pvt}"
        yield f"sdf/{name}/{TOP}__{name}.sdf"


def without_times(raw):
    """Clear only the two six-field dates in GDS BGNLIB and BGNSTR records."""
    data = bytearray(raw)
    pos = libs = cells = 0
    while pos + 4 <= len(data):
        n, tag = struct.unpack_from(">HH", data, pos)
        if n < 4 or n % 2 or pos + n > len(data):
            raise ValueError(f"Malformed GDS record at byte {pos}")
        if tag in (0x0102, 0x0502):
            if n != 28:
                raise ValueError(f"Unexpected timestamp fields at byte {pos}")
            data[pos + 4:pos + n] = bytes(24)
            libs += tag == 0x0102
            cells += tag == 0x0502
        pos += n
        if tag == 0x0400:  # ENDLIB, possibly followed by zero padding
            if n != 4 or libs != 1 or not cells or any(data[pos:]):
                raise ValueError("Invalid GDS library or trailing data")
            return data
    raise ValueError("Missing ENDLIB")


def digest(path):
    data = path.read_bytes()
    if not data:
        raise ValueError(f"Empty file {path}")
    if path.suffix == ".gds":
        data = without_times(data)
    elif path.suffix in (".sdf", ".spef"):
        date = (rb'(?m)^ \(DATE "[^"\r\n]+"\)$' if path.suffix == ".sdf"
                else rb'(?m)^\*DATE "[^"\r\n]+"$')
        fields = list(re.finditer(date, data))
        if len(fields) != 1 or fields[0].start() >= 256:
            raise ValueError(f"Expected one date in the header of {path}")
        data = data[:fields[0].start()] + data[fields[0].end():]
    return sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("final", type=Path, nargs="?", default=Path("runs/wokwi/final"))
    p.add_argument("--check", type=Path, help="compare with a previously saved JSON manifest")
    args = p.parse_args()
    hashes = {name: digest(args.final / name) for name in files()}
    if args.check is None:
        print(json.dumps(hashes, sort_keys=True, indent=2))
        return
    saved = json.loads(args.check.read_text())
    errors = 0
    for name in sorted(set(saved) | set(hashes)):
        if saved.get(name) != hashes.get(name):
            errors += 1
            print(f"Different {name}")
            print(f"  Expected {saved.get(name)}")
            print(f"  Observed {hashes.get(name)}")
    if errors:
        raise SystemExit(f"{errors} differences from {args.check}")
    print(f"PASS all {len(hashes)} layout, netlist and timing files match after removing dates")


if __name__ == "__main__":
    main()
