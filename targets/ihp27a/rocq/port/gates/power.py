#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Restore OpenROAD's powered listing. Rocq checks both byte streams."""
import hashlib
from pathlib import Path
import re
import sys

from netlist import CELLS, HEADER, PIN, POWER, insist

EXPECTED = "f678e550031fa565a6cf319031908fc967519ba1ec4a4b374eab432fc0ea82d4"


def supply(match):
    name, instance, actual = match.groups()
    pins = dict(PIN.findall(actual))
    insist(not (pins.keys() & POWER.keys()), instance)
    pins.update(POWER)
    ports = ",\n    ".join(f".{p}({pins[p]})" for p in CELLS[name][2] if p in pins)
    return f" {name} {instance} ({ports});\n"


def restore(path):
    data = path.read_bytes().decode("ascii")
    header = HEADER.replace("    VPWR,\n    VGND,\n", "").replace(" inout VPWR;\n inout VGND;\n", "")
    insist(data.startswith(header), "unexpected IHP wrapper")
    body = re.sub(r"^ (sg13cmos5l_\w+) (\w+) \(([^;]*)\);\n", supply, data[len(header):], flags=re.M)
    raw = (HEADER + body).encode("ascii")
    insist(hashlib.sha256(raw).hexdigest() == EXPECTED, "powered netlist differs from route")
    return raw


if __name__ == "__main__":
    sys.stdout.buffer.write(restore(Path(sys.argv[1])))
