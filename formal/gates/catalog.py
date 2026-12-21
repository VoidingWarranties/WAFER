#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate the pinned SKY130 HD digital contracts in the checker."""
import hashlib
import json
from pathlib import Path
import re
import sys
from netlist import library, insist

LIBERTY_SHA = "8e78e14442062dba34d414fca6490b2f6b96038d4510d1438ca44fee31487135"
CATALOG = Path(__file__).with_name("sky130.json")
PREFIX = "sky130_fd_sc_hd__"


def inventory(liberty, kinds):
    insist(hashlib.sha256(liberty.read_bytes()).hexdigest() == LIBERTY_SHA,
           "unexpected SKY130 Liberty file")
    return library(liberty, kinds)


def propose(liberty, paths):
    used = set()
    for path in paths:
        used.update(re.findall(r'^ (sky130_\w+__\w+) ', path.read_text(), re.M))
    cells = inventory(liberty, used)
    lines = []
    for name, (args, funcs) in sorted(cells.items()):
        lines.append(json.dumps(name) + ": " + json.dumps([args, funcs], sort_keys=True))
    print("{\n  " + ",\n  ".join(lines) + "\n}")


def forms():
    cells = json.loads(CATALOG.read_text())
    for kind, (args, funcs) in sorted(cells.items()):
        for output in sorted(funcs):
            yield kind, tuple(args), output, funcs[output]
        if not funcs or (args == ["A"] and len(funcs) == 1):
            yield kind, tuple(args), "", ""


def dnf(args, function):
    if function == "1":
        return [[]]
    if function == "0":
        return []
    return [[(args.index(x.lstrip("!")), x.startswith("!")) for x in s[1:-1].split("&")]
            for s in function.split(" | ")]


def list_of(items):
    return "[" + ";".join(items) + "]"


def generate(liberty):
    cells = json.loads(CATALOG.read_text())
    insist(cells == json.loads(json.dumps(inventory(liberty, cells))), "stale cell catalog")
    print("""(* Generated from formal/gates/sky130.json by catalog.py. *)
From WAFER Require Export Format.
From Coq Require Import List String.
Import ListNotations Format CellLogic.
Local Open Scope string_scope.
Module SkyCells.
  Definition masters := [alias""", end="")
    for kind, args, out, function in forms():
        if not out:
            expr = "Passive"
        elif function == "IQ":
            insist(args == ("CLK", "D") and out == "Q", kind)
            expr = "Rising"
        elif function == "(A)":
            expr = "Buffer"
        else:
            terms = list_of(list_of(f"({i}%nat,{str(neg).lower()})" for i, neg in row)
                            for row in dnf(args, function))
            expr = f"(Combinational {terms})"
        body = str(not kind.endswith("__tapvpwrvgnd_1")).lower()
        pins = list_of(json.dumps(x) for x in args)
        print(f';\n    make_master "{kind}" {pins} "{out}" {body} {expr}', end="")
    print(""" ].
  Definition lib := array_of alias masters.
End SkyCells.""")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        propose(Path(sys.argv[1]), list(map(Path, sys.argv[2:])))
    else:
        generate(Path(sys.argv[1]))
