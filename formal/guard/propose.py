#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Produce a synchronous AIGER candidate and hints for two independent evaluations."""
import argparse
from functools import reduce
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gates"))
from embed import pack
from evidence import header, include, payload, solver
from miter import Graph
from netlist import insist


INPUTS = "clk cold_n sealed prepared prepare_ok has_start launch tx:8 flags:6 req_ready req_fault resp_data:64"
STATE = "done status:8 header:8 fetching address:32 mode:4 beat:3 idx:3 partial:64 response:56"
OUTPUTS = ("rx:8 handshake:2 core_rst_n boot_bank start_bank preparing published ready aborted "
           "done status:8 req_valid req_header:8 req_fetch req_addr:32 req_data:64")


def expand(fields):
    for field in fields.split():
        label, has_width, width = field.partition(":")
        if has_width:
            for j in range(int(width)):
                yield f"{label}[{j}]"
        else:
            yield label


def symbolize(rows):
    # Yosys uses zero-based indices for [7:2]. AIGER order is unchanged.
    expected = {f"{c}{j}": name for c, spec in zip("ilo", [INPUTS, STATE, OUTPUTS])
                for j, name in enumerate(expand(spec))}
    actual = {}
    for line in rows:
        if line == "c":
            break
        tag, *labels = line.split()
        insist(tag not in actual, "duplicate symbol")
        actual[tag] = labels
    insist(actual.keys() == expected.keys(), "incorrect symbols")
    for k, v in expected.items():
        insist(v in actual[k], f"wrong pin or latch {k} expected {v} in {actual[k]}")
    return [f"{k} {v}" for k, v in expected.items()]


class Guard(Graph):
    def __init__(self, source):
        self.gates, self.reference, self.lookup = [], [], {}
        for line in source.read_text().splitlines():
            kind, *data = line.split()
            if kind == "g":
                x, y, z = map(int, data)
                insist(self.meet(x, y) == z, "bad reference index")
            else:
                insist(kind == "o" and len(data) == 1, "bad observation")
                self.reference.append(int(data[0]))
        self.num_source = len(self.gates)
        insist(len(self.reference) == 312, "wrong guard interface")

    def load(self, netlist, out):
        rows = netlist.read_text(encoding="ascii").splitlines()
        tag, *widths = rows[0].split()
        total, inputs, state, outputs, count = map(int, widths)
        insist(tag == "aag" and (inputs, state, outputs) == (87, 180, 132), "header")
        insist(total == inputs + state + count, "number of gates")
        slots = [1]  # opposite polarity for the AIGER zero literal
        for i in range(1, inputs + state + 1):
            slots.append(2 * (i + 1))
        self.data = []
        for j, line in enumerate(rows[1:inputs+state+1], 1):
            fields = list(map(int, line.split()))
            if j <= inputs:
                insist(fields == [2 * j], "input id")
            else:
                insist(len(fields) == 3 and fields[0] == fields[2] == 2 * j, "latch")
                self.data.append(fields[1])
        start = inputs + state + 1
        self.data += list(map(int, rows[start:start+outputs]))
        start += outputs
        self.nodes = []

        def use(v):
            insist(0 <= v < 2 * len(slots), "reference outside computed prefix")
            return slots[v // 2] ^ (v & 1)

        for line in rows[start:start+count]:
            z, x, y = map(int, line.split())
            insist(z == 2 * len(slots) and x >= y, "noncanonical AND")
            self.nodes.append(pack(x, y))
            slots.append(self.meet(use(x), use(y)))
        names = symbolize(rows[start+count:])
        out.write_text("\n".join(rows[:start+count] + names) + "\n", encoding="ascii")
        self.target = list(map(use, self.data))
        self.num_impl = len(self.gates) - self.num_source

    def solve(self, root, sweep):
        self.diffs = [self.xor(x, y) for x, y in zip(self.reference, self.target, strict=True)]
        self.bad = reduce(self.join, self.diffs, 1)
        insist(self.bad >= 4, "constant miter")
        self.dimacs(root / "miter.cnf")
        with (root / "goals").open("w") as f:
            for i, x in enumerate(self.diffs):
                if x != 1:
                    print(-(x >> 1) if x & 1 else x >> 1, f"output-{i}", file=f)
        print(f"Comparing 312 signals, {self.diffs.count(1)} structural matches", flush=True)
        subprocess.run([sweep, root], check=True)

    def package(self, root):
        with (root / "GuardData.v").open("w") as f:
            header(f)
            raw = (root / "guard.aag").read_bytes()
            groups = {"aag": list(raw), "cells": self.nodes, "ports": self.data,
                      "circuit": [pack(*g) for g in self.gates],
                      "gold": self.reference, "mapped": self.target}
            for name, values in groups.items():
                payload(root, name, values)
            include(f, root, groups.keys())
            print(f"Definition mismatch := {self.bad}%uint63.", file=f)
            solver(root, f)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build", type=Path, default=Path("build/rocq"))
    args = ap.parse_args()
    root = args.build / "guard"
    graph = Guard(args.build / "guard.aig")
    graph.load(root / "yosys.aag", root / "guard.aag")
    graph.solve(root, args.build / "sweep")
    graph.package(root)
