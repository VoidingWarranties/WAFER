#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Collect replay hints, preserving file, line and original assertion.

Each batch has one candidate and a snapshot of the catalog it needs.
Suppress unreferenced ambient bindings for closed instances. The RTL
proposes a number of clocks and answers. The kernel has to reproduce
each of them. No hint can select the PC or initial memory.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import boot
from run import Simulator
from sable import Trap
from spec import compile_wast, imports, step
from station_spec import requests


class Capture(Simulator):
    def __init__(self, independent):
        super().__init__(seed=0, limit=3_000_000_000, checked_boot=True)
        self.independent = independent
        self.entries = {}
        self.owners = {}
        self.current = None
        self.command = None

    def instantiate(self, binary, imports=None):
        command = self.command
        if id(command) in self.independent:
            imports = {}
        catalog, objects = boot.catalogue(imports)
        name = binary.name
        row = dict(line=command["line"], kind=command["type"], module=binary.read_bytes().hex(),
                   count=len(objects), catalog=catalog.hex(), calls=[])
        assert name not in self.entries
        self.entries[name] = self.current = row
        start, counts = self.boot_cycles, self.checked_reports.copy()
        try:
            m = super().instantiate(binary, imports)
            self.owners[id(m)] = row
            return m
        finally:
            decisions = [i for i, (a, b) in enumerate(zip(counts, self.checked_reports)) if b == a+1]
            if len(decisions) == 1:
                row["code"] = decisions[0]
            # pins.cpp counts the two reset edges and stops before the
            # HALT sampling edge. The formal model counts only the latter.
            row["clocks"] = self.boot_cycles - start - 1
            self.current = None

    def invoke(self, module, entry, args=()):
        first = self.current is not None
        row = self.current if first else self.owners.get(id(module))
        if (row is None or row["count"] or
                (not first and (id(self.command) not in self.independent or not isinstance(entry, str)))):
            return super().invoke(module, entry, args)
        call = dict(name=None if first else entry.encode().hex(), args=list(args),
                    line=self.command["line"], status=0, value=None)
        row["calls"].append(call)
        start = self.cycles
        try:
            call["value"] = super().invoke(module, entry, args)
            return call["value"]
        except Trap as trap:
            call["status"] = trap.code
            raise
        finally:
            call["clocks"] = self.cycles - start - 1


def collect(file):
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        commands = compile_wast(file, folder)
        skip = Counter()
        batches = requests(commands, folder, skip)
        independent = {id(c) for _, mod, calls in batches for c in [mod, *calls]}
        sim = Capture(independent)
        registry, instances = imports(), {}
        for command in commands:
            sim.command = command
            step(sim, command, folder, registry, instances)
        binaries = [command for command in commands if "filename" in command
                    and command.get("module_type") != "text"]
        assert len(sim.entries) == len(binaries)
        for cmd, row in zip(binaries, sim.entries.values()):
            if cmd["type"] in ("assert_invalid", "assert_malformed"):
                # No catalog entries participate in decoding and validation.
                assert row["code"] == (2 if cmd["type"] == "assert_malformed" else 3)
            if row["count"]:
                assert not row["calls"]
        calls = [call for row in sim.entries.values() for call in row["calls"]]
        n = sum(c["action"]["type"] == "invoke" for _,_,cs in batches for c in cs)
        assert n == sum(call["name"] is not None for call in calls)
        print(file.name, len(binaries), len(calls), sum(r["clocks"] for r in sim.entries.values()),
              sum(t["clocks"] for t in calls), flush=True)
        return sim.entries


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Python assertions must be enabled")
    files = sorted(args.core.glob("*.wast"))
    assert len(files) == 73
    args.output.mkdir(parents=True, exist_ok=True)
    counts = Counter()
    # Put the long table and stack tests first for independent replay.
    priority = ["br_table", "skip-stack-guard-page", "names", "call", "func"]
    for file in sorted(files, key=lambda p: priority.index(p.stem) if p.stem in priority else len(priority)):
        rows = collect(file)
        counts.update(r["code"] for r in rows.values())
        (args.output / (file.stem+".json")).write_text(json.dumps(rows, separators=(",", ":"))+"\n")
    print(counts)
    assert counts == {1:782, 2:661, 3:989, 4:63, 5:32}


if __name__ == "__main__":
    main()
