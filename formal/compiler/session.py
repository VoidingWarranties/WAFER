#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Share the serializer, power-on, and session proofs across both loaders.

Discard theorems specific to the compiled C image before specializing
names. TreeReset and TreeHandoff supply the stronger boot theorems here.
"""
from pathlib import Path
import sys

import guard


def cut(text, start, end):
    a = text.index(start)
    b = text.index(end, a)
    return text[:a] + text[b:]


def instantiate(src, dest):
    guard.NAMES.extend("""GuardSystem GuardEnd GuardSession Bench BenchCalls
                       RamLink EchoPort EchoSchedule EchoWire""".split())
    text = src.read_text()
    if src.stem == "GuardSystem":
        text = cut(text, "  Section Boot.", "  Section Execution.")
        text = cut(text, "  Theorem publish ", "End GuardSystem.")
    elif src.stem == "GuardEnd":
        text = cut(text, "  Theorem candidate ", "  Theorem guest ")
        text = cut(text, "  Lemma accept ", "  Lemma reject ")
    elif src.stem == "GuardSession":
        text = cut(text, "  Theorem publish ", "End GuardSession.")
    elif src.stem == "Bench":
        text = guard.replace(text, "Require Export GuardSession BootReplay.",
                             "Require Export GuardSession.")
        text = cut(text, "  Definition port ", "  Definition refused ")
        text = cut(text, "  Lemma denial ", "  Definition approved ")
        text = cut(text, "  Theorem checked ", "End Bench.")
    elif src.stem == "BenchCalls":
        text = guard.replace(text, "Require Export BenchBoot.", "Require Export Bench.")
        text = cut(text, "  Section Handoff.", "End BenchCalls.")
    elif src.stem == "EchoPort":
        text = guard.replace(text, "Require Export EchoBoot EchoGuest BootRam RamLink.",
                             "Require Export EchoGuest RamLink.")
        text = cut(text, "  Lemma boot ", "  Lemma invoke ")
    temp = dest.with_suffix(".in")
    temp.write_text(text)
    try:
        guard.instantiate(temp, dest)
    finally:
        temp.unlink()


if __name__ == "__main__":
    instantiate(Path(sys.argv[1]), Path(sys.argv[2]))
