#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Package raw hints for independent checking. Integers are little endian."""
from array import array
import sys

from embed import pack


def save(path, values):
    a = array("Q", values)
    if sys.byteorder != "little":
        a.byteswap()
    with path.open("wb") as f:
        a.tofile(f)


def payload(root, name, values):
    save(root / (name + ".bin"), values)


def header(f, arrays=True):
    prefix = "Uint63 PArray " if arrays else ""
    print(f"From Coq Require Import {prefix}List. Import ListNotations.", file=f)
    print('Declare ML Module "wafer_data.words".', file=f)


def include(f, root, names):
    for name in names:
        path = root / (name + ".bin")
        if '"' in str(path):
            raise ValueError(path)
        print(f'WAFERWords {name} "{path}".', file=f)


def problem(root, graph, f):
    payload(root, "extension", (pack(*g) for g in graph.gates[graph.num_source:]))
    payload(root, "observations", graph.target)
    include(f, root, ["extension", "observations"])
    print(f"Definition mismatch := {graph.bad}%uint63.", file=f)


def solver(root, f):
    conflict = int((root / "conflict").read_text())
    if not (0 < conflict < 2**21):
        raise ValueError("invalid certificate length")
    names = []
    with (root / "resolution.bin").open("rb") as stream:
        while data := stream.read(65536 * 8):
            name = "proof" + str(len(names))
            names.append(name)
            (root / (name + ".bin")).write_bytes(data)
    include(f, root, names)
    print("Definition resolution := " + " :: ".join(names + ["nil"]) + ".", file=f)
    print(f"Definition conflict := {conflict}%uint63.", file=f)


def blocks(f, root, names):
    """Load large primitive arrays as smaller literals for coqchk."""
    print("From WAFER Require Import BlockData.", file=f)
    for name in names:
        path = root / (name + ".bin")
        chunk = 16384 * 8
        if path.stat().st_size <= chunk:
            include(f, root, [name])
            continue
        parts = []
        with path.open("rb") as stream:
            while data := stream.read(chunk):
                label = f"{name}_block{len(parts)}"
                (root / (label + ".bin")).write_bytes(data)
                parts.append(label)
        include(f, root, parts)
        print(f"Definition {name} := BlockData.join [" + ";".join(parts) + "].", file=f)
