#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Reuse the source combinators with a second, certified interpretation.

Only elaborates definitions. Erasure back to the original Kôika expressions
is proved by conversion in Clock.v. This script cannot establish that fact.
"""
from pathlib import Path

rtl = Path("formal/rtl")


def read(name):
    return (rtl / (name + ".v")).read_text()


def section(s, start, end=None):
    i = s.index(start)
    print(s[i:s.index(end, i) if end else None].strip())


print("""(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Mirror.
Import ListNotations Mirror.
Module Logic.
Local Open Scope N_scope.""")
h = read("Hardware")
section(h, "Definition inc ", "Definition eqs ")
section(h, "Definition bits_lo ", "(* Updates")
section(h, "Definition putn ", "Definition both ")
section(h, "Definition seqp ", "Definition either ")
section(h, "Definition when_ ", "Definition value ")
section(h.replace("hw_scope", "mirror_scope"), "Declare Scope")
print("Local Open Scope mirror_scope.")
section(read("States"), "Definition encoded ", "Example encodings")
for stem in ("Transfer", "Integer", "Floating", "Numeric", "Decoder", "Control"):
    if stem in ("Decoder", "Control"):
        print("Import Bus.")
    section(read(stem), "Module ")
print("""Definition update := either (pin RstN) (both Engine.cycle Numeric.cycle) Mirror.reset.
Definition program r := if observation r then Bus.pins else update.
End Logic.""")
