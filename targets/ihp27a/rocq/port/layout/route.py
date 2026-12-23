#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Untrusted SREF naming hints and a byte-for-byte slice of the routed masters."""
import gzip
from pathlib import Path
import re
import struct
import sys

TOP = b"tt_um_wasm1_wafer"


def records(data):
    p = 0
    while p < len(data):
        size, code = struct.unpack_from(">HH", data, p)
        if size < 4 or p + size > len(data):
            raise ValueError(f"bad record at {p}")
        yield p, code, data[p+4:p+size]
        p += size


def masters(data):
    for p, code, payload in records(data):
        if code == 0x0502:
            start = p
        if code == 0x0606 and payload.rstrip(b"\0") == TOP:
            return data[:start] + b"\x00\x04\x04\x00"
    raise ValueError("missing WAFER structure")


def references(data):
    """Look up the origin and reflection flags from each unnamed cell reference."""
    sizes = {}
    current = b""
    for p, code, payload in records(data):
        if code == 0x0606:
            current = payload.rstrip(b"\0")
        elif code in (0x0800, 0x0a00):
            layer = purpose = cell = None
            flip = rotate = False
            start = p
        elif code == 0x0d02:
            layer = int.from_bytes(payload, "big")
        elif code == 0x0e02:
            purpose = int.from_bytes(payload, "big")
        elif code == 0x1206:
            cell = payload.rstrip(b"\0")
        elif code == 0x1a01:
            flip = payload == b"\x80\0"
        elif code == 0x1c05:
            rotate = payload == bytes.fromhex("42b4000000000000")
        elif code == 0x1003:
            if layer == 189 and purpose == 4:
                sizes[current] = struct.unpack_from(">ii", payload, 16)
            if current == TOP and cell and cell.startswith(b"sg13cmos5l_"):
                x, y = struct.unpack(">ii", payload)
                w, h = sizes[cell]
                mx, my = rotate, rotate ^ flip
                orient = {(0, 0): b"N", (0, 1): b"FS", (1, 0): b"FN", (1, 1): b"S"}[mx, my]
                yield start, (cell, x-mx*w, y-my*h, orient)
        elif code == 0x1100:
            layer = purpose = cell = None


def propose(data, path):
    # The DEF is used only to regenerate the proposals. It is never an input
    # to the trusted checker. The verifier accounts for every cell on both sides.
    pattern = rb"^ +- (\w+) (sg13cmos5l_\w+) [^;]*\+ PLACED \( (\d+) (\d+) \) (\w+) ;"
    names = dict()
    for name, cell, x, y, orient in re.findall(pattern, path.read_bytes(), re.M):
        key = cell, int(x), int(y), orient
        if key in names:
            raise ValueError(f"duplicate placement {key}")
        names[key] = name
    result = [names.pop(key) for _, key in references(data)]
    if names or len(result) != 28768:
        raise ValueError("unexpected placement count")
    return b"".join(name + b"\n" for name in result)


def directory(data, path):
    words, labels = [], bytearray()
    for (p, _), name in zip(references(data), gzip.decompress(path.read_bytes()).splitlines(), strict=True):
        index = p >> 5
        if len(words) > index or not 0 < len(name) < 256:
            raise ValueError(f"bad name span at {p}")
        words.extend([0] * (index - len(words)))
        words.append(len(labels) | len(name) << 32)
        labels.extend(name)
    return words, (int.from_bytes(labels[i:i+7], "little") for i in range(0, len(labels), 7))


if __name__ == "__main__":
    command, source, out, *args = sys.argv[1:]
    data = Path(source).read_bytes()
    if command == "masters":
        Path(out).write_bytes(masters(data))
    elif command == "propose":
        with Path(out).open("wb") as f, gzip.GzipFile("", "wb", fileobj=f, mtime=0) as z:
            z.write(propose(data, Path(args[0])))
    else:
        raise ValueError(command)
