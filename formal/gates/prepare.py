#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""One deterministic candidate for the supplied powered Verilog bytes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
from evidence import header, problem, solver
from miter import options, produce
from netlist import insist
from physical import encode


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    args = options()
    root = args.out
    sweep = Path(os.environ["SWEEP"]).resolve()
    original = args.netlist.read_bytes()
    nets, devices, graph = produce(args)
    encode(args, nets, devices, graph)
    insist(original == args.netlist.read_bytes(), "netlist changed during encoding")
    with (root / "bytes.bin").open("rb") as f:
        rebuilt = b"".join(word[:7] for word in iter(lambda: f.read(8), b""))
    insist(rebuilt == original.ljust(len(rebuilt), b"\x00"), "input byte comparison")
    subprocess.run([sweep, root], check=True)
    with (root / "GateData.v").open("w") as f:
        header(f)
        problem(root, graph, f)
        solver(root, f)
    files = dict(netlist=args.netlist, liberty=args.liberty, reference=args.source,
                 cnf=root / "miter.cnf", certificate=root / "resolution.bin")
    data = {k: digest(v) for k, v in files.items()}
    data.update(size=len(original), statements=len(devices), nets=len(nets), flops=len(graph.flops),
                source_nodes=graph.num_source, implementation_nodes=graph.num_impl,
                clauses=len(graph.gates) * 3 + 1,
                conflict=int((root / "conflict").read_text()))
    insist(original == args.netlist.read_bytes(), "netlist changed during proof search")
    (root / "inputs.json").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
