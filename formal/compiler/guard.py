#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Instantiate the existing guard proofs for the dedicated tree mailbox.

All outputs are ordinary Rocq sources, rechecked against the second AIGER
file. The only changes to the guard circuit are the two boot permissions.
"""
from pathlib import Path
import re
import sys

NAMES = """GuardPort PacketState Serializer FailStop GuardTrace
GuardLogic GuardMode GuardWords GuardNext GuardFile GuardCheck GuardRange
GuardRun GuardBus GuardPhase GuardStore GuardLink GuardFabric GuardEvents
GuardData""".split()


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one copy of {old!r}")
    return text.replace(old, new)


def instantiate(src, dest):
    text = src.read_text()
    if src.stem == "GuardLogic":
        text = replace(text, """chooseb (is tag 5) (wide &&& (user ||| (less addr (lit 32 Protection.globals) &&&
      (rd ||| is addr 0))))""", "chooseb (is tag 5) (user &&& wide)")
        text = replace(text, "chooseb (is tag 10) (user &&& wide)",
                       "chooseb (is tag 10) (chooseb boot_bank (wide &&& is addr 0) wide)")
    text = re.sub(r"\bProtection\.(allowed|limited)\b", r"TreePermit.\1", text)
    if src.stem in ("GuardPort", "FailStop"):
        text = replace(text, "From Sable Require Export ", "From Sable Require Export TreePermit ")
    if src.stem == "GuardWords":
        text = replace(text, "TreePermit.allowed,Protection.width_ok,",
                       "TreePermit.allowed,Protection.allowed,Protection.width_ok,")
        text = replace(text, "destruct tag as", "destruct (val GuardLogic.boot_bank f); destruct tag as")
        text = replace(text, "all: destruct u;try reflexivity;exfalso;lia.",
                       "all: try (symmetry;apply andb_true_r).\n"
                       "    all: destruct u;try reflexivity;exfalso;lia.")
    text = re.sub(r"\b(" + "|".join(NAMES) + r")\b", r"Tree\1", text)
    if not dest.exists() or dest.read_text() != text:
        dest.write_text(text)


if __name__ == "__main__":
    instantiate(Path(sys.argv[1]), Path(sys.argv[2]))
