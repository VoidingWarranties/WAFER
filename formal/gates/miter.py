#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Construct shared AIG hints and a SAT problem for checked equivalence."""
import argparse
from functools import reduce
from pathlib import Path
from netlist import insist, parse, order


class Graph:
    def __init__(self, path):
        self.gates = []
        self.lookup = {}
        self.inputs = {}
        self.wires = []
        self.reference = []
        for line in path.read_text().splitlines():
            k, *args = line.split()
            if k == "g":
                x, y, z = map(int, args)
                insist(self.meet(x, y) == z, "bad graph index")
            elif k in ("o", "q"):
                self.wires.append((k, args[0], int(args[1])))
                self.reference.append(int(args[2]))
            elif k == "p":
                self.inputs[args[0]] = int(args[1])
            else:
                raise ValueError(line)
        self.num_source = len(self.gates)
        insist(len(self.reference) == 647 and len(self.inputs) == 18, "bad core interface")

    def meet(self, x, y):
        if x == 1 or y == 1 or x == y ^ 1:
            return 1
        if x == 0 or x == y:
            return y
        if y == 0:
            return x
        pair = min(x, y), max(x, y)
        if pair in self.lookup:
            return self.lookup[pair]
        z = 2 * (643 + len(self.gates))
        insist(pair[1] < z, f"noncausal {pair} {z}")
        self.gates.append((*pair, z))
        self.lookup[pair] = z
        return z

    def join(self, a, b):
        return self.meet(a ^ 1, b ^ 1) ^ 1

    def xor(self, a, b):
        return self.meet(self.join(a, b), self.meet(a, b) ^ 1)

    def dnf(self, f, args):
        if f in ("0", "1"):
            return int(f) ^ 1

        def term(row):
            return reduce(self.meet, (args[t.lstrip("!")] ^ t.startswith("!") for t in row[1:-1].split("&")))

        return reduce(self.join, map(term, f.split(" | ")))

    def powered(self, nets, devices):
        self.flops, self.sequence = order(nets, devices)
        # OpenROAD can choose a surviving vector alias for the Y bank.
        # These guesses determine the comparison, never its conclusion.
        for j in range(64):
            alias = f"w1199[{j}]" if j < 7 else f"w1026[{j-7}]"
            if alias in self.flops:
                self.flops[f"y[{j}]"] = self.flops.pop(alias)
        ids = {name: num for k, name, num in self.wires if k == "q" and name in self.flops}
        insist(self.flops.keys() == ids.keys() and len(set(ids.values())) == len(ids) == 619,
               f"unmatched registers: {sorted(set(self.flops) - set(ids))[:8]}")
        data = self.inputs | {"VGND": 1, "VPWR": 0, "clk": None}
        for name, num in ids.items():
            data[devices[self.flops[name]].dst] = num
        for i in self.sequence:
            d = devices[i]
            if d.dst:
                args = {k: data[d.ports[k]] for k in d.inputs}
                data[d.dst] = self.dnf(d.function, args) if None not in args.values() else None
        self.data = data
        self.by_q = {q: data[devices[self.flops[n]].ports["D"]] for n, q in ids.items()}
        self.by_q[1] = 1
        self.target = [self.by_q[q] if k == "q" else data[name] for k, name, q in self.wires]
        self.num_impl = len(self.gates) - self.num_source

    def compare(self):
        self.diffs = [self.xor(x, y) for x, y in zip(self.reference, self.target, strict=True)]
        self.bad = reduce(self.join, self.diffs, 1)
        insist(self.bad >= 4, "unexpected constant miter")
        print(f"Graph contains {self.num_source} reference ANDs, {self.num_impl} implementation ANDs "
              f"and {len(self.gates) - self.num_source - self.num_impl} miter ANDs. "
              f"{self.diffs.count(1)} / 647 results are structurally identical.", flush=True)

    def dimacs(self, path):
        def var(lit):
            insist(lit >= 4, "unexpected constant in CNF")
            return -(lit >> 1) if lit & 1 else lit >> 1

        with path.open("w") as fd:
            print("p cnf", 642 + len(self.gates), 3 * len(self.gates) + 1, file=fd)
            for pair in self.gates:
                x, y, z = map(var, pair)
                print(x, -z, 0, file=fd)
                print(y, -z, 0, file=fd)
                print(-x, -y, z, 0, file=fd)
            print(var(self.bad), 0, file=fd)


def options():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("netlist", type=Path)
    ap.add_argument("liberty", type=Path)
    ap.add_argument("--source", type=Path, default=Path("build/rocq/source.aig"))
    ap.add_argument("--out", type=Path, default=Path("build/rocq/equiv"))
    return ap.parse_args()


def produce(args):
    nets, devices = parse(args.netlist, args.liberty)
    graph = Graph(args.source)
    graph.powered(nets, devices)
    graph.compare()
    args.out.mkdir(parents=True, exist_ok=True)
    graph.dimacs(args.out / "miter.cnf")
    differences = [(str(-(n >> 1) if n & 1 else n >> 1), name)
                   for n, (_, name, _) in zip(graph.diffs, graph.wires) if n != 1]
    (args.out / "goals").write_text("".join(f"{i} {name}\n" for i, name in differences))
    return nets, devices, graph


if __name__ == "__main__":
    produce(options())
