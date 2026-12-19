#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Prove one-clock equivalence between generic synthesis and a SKY130 netlist.

Both designs must use the same register encoding. Compare the D inputs as
well as the pins for every combination of Q and primary input bits. This
also checks synchronous reset. See docs/verification.md for assumptions.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

TOP = "tt_um_wasm1_sable"
OUT = Path("build/equiv")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def yosys(label, script):
    subprocess.run(["yosys", "-ql", str(OUT / (label + ".log")), "-p", script], check=True)


def extract(path):
    module = json.loads(path.read_text())["modules"][TOP]
    aliases = defaultdict(set)
    for name, net in module["netnames"].items():
        if len(net["bits"]) == 1:
            aliases[net["bits"][0]].add(name)

    pairs = {}
    for name, cell in list(module["cells"].items()):
        kind, pins = cell["type"], cell["connections"]
        if kind == "$scopeinfo":
            del module["cells"][name]
            continue
        require(all(b not in ("x", "z") for pin in pins.values() for b in pin),
                f"undefined value in {name}")
        if kind == "$_DFF_P_":
            require(pins["C"] == module["ports"]["clk"]["bits"], f"unexpected clock on {name}")
            q, d = pins["Q"][0], pins["D"][0]
            require(q not in pairs, f"duplicate register driver {name}")
            pairs[q] = (d, aliases[q])
            del module["cells"][name]
        else:
            require(kind in ("$_NOT_", "$_OR_", "$_AND_", "$_XOR_", "$_MUX_", "$mux"),
                    f"unsupported cell {kind}")
    require(pairs, "no registers found")
    return module, pairs


def match(reference, mapped):
    # Net names propose a correspondence only. ABC must prove every pair.
    names = {name: q for q, (_, aliases) in reference.items() for name in aliases}
    result = {}
    for gate_q, (_, aliases) in mapped.items():
        candidates = {names[n] for n in aliases if n in names}
        if candidates:
            require(len(candidates) == 1, f"ambiguous register {aliases}")
            q = candidates.pop()
            require(q not in result, f"duplicate match {aliases}")
            result[q] = gate_q

    # Yosys infers a small registered decode ROM without public RTL names.
    # Its bit order is preserved in the synthesized instance numbering.
    left = sorted((min(reference[q][1]), q) for q in set(reference) - set(result))
    right = sorted((min(s for s in mapped[q][1] if s.endswith(".Q")), q)
                   for q in set(mapped) - set(result.values()))
    require(len(left) == len(right) and all("proc_rom" in name for name, q in left),
            "unmatched state elements or different encoding")
    print(f"Matched {len(result)} named and {len(left)} ROM state bits")
    for (_, q), (_, gate_q) in zip(left, right):
        result[q] = gate_q
    return result


def circuit(label, module, pairs, order, tmp):
    require(sorted(order) == sorted(pairs), "register map is not bijective")
    ports = module["ports"]
    ports["reg_inputs"] = dict(direction="input", bits=order)
    ports["reg_outputs"] = dict(direction="output", bits=[pairs[q][0] for q in order])
    module["ports"] = dict(sorted(ports.items()))
    module["netnames"] = {name: dict(hide_name=0, bits=p["bits"], attributes={})
                          for name, p in ports.items()}
    path = tmp / (label + ".json")
    path.write_text(json.dumps(dict(modules={label: module})))
    yosys(label, f"read_json {path}; hierarchy -check -top {label}; check -assert; "
          f"opt_clean; techmap; aigmap; write_aiger -symbols {OUT}/{label}.aig")


def prove(args, temp):
    abc = shutil.which("yosys-abc") or shutil.which("berkeley-abc")
    require(abc, "install yosys-abc or berkeley-abc")
    print("Netlist SHA-256", sha256(args.netlist.read_bytes()).hexdigest())
    # Unpowered designs have no signal connections to taps and fillers.
    # Any connected port on these physical-only instances is an error.
    empty = temp / "empty.v"
    empty.write_text("".join(f"module sky130_fd_sc_hd__{cell} (); endmodule\n"
                             for cell in ("tapvpwrvgnd_1", "fill_1", "fill_2", "fill_4", "fill_8")))
    rtl = " ".join(f'"{s}"' for s in args.sources)
    yosys("reference", f"read_verilog {rtl}; synth -top {TOP} -flatten -noabc; "
          "dffunmap; techmap; opt_clean; splitnets; opt -full -noff; "
          f"check -assert; write_json {temp}/ref.json")
    # Save a separate executable model of the actual cell connections before
    # cutting any state elements for ABC. No RTL files enter this Yosys run.
    yosys("sky130", 'read_liberty -ignore_miss_func -ignore_miss_dir -ignore_miss_data_latch '
          f'"{args.liberty}"; read_verilog {empty} "{args.netlist}"; '
          f"hierarchy -check -top {TOP}; flatten; proc; opt_clean; check -assert; "
          f"write_verilog -noattr {OUT}/gates.v; techmap; opt_clean; "
          f"check -assert; splitnets; write_json {temp}/mapped.json")
    a, qa = extract(temp / "ref.json")
    b, qb = extract(temp / "mapped.json")
    def interface(m):
        return {n: (p["direction"], len(p["bits"])) for n, p in m["ports"].items()}
    require(interface(a) == interface(b), "port mismatch")
    outputs = sum(n for direction, n in interface(a).values() if direction == "output")
    bijection = match(qa, qb)
    order = sorted(bijection)
    with (OUT / "state-map.tsv").open("w") as f:
        for bit, q in enumerate(order):
            label = min(qa[q][1], key=lambda n: (len(n), n))
            name = sorted(n for n in qb[bijection[q]][1] if n.endswith(".Q"))
            print(bit, label, ",".join(name), sep="\t", file=f)
    circuit("gold", a, qa, order, temp)
    circuit("gate", b, qb, [bijection[q] for q in order], temp)
    run = subprocess.run([abc, "-c", "cec -T 300 gold.aig gate.aig"], cwd=OUT,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    (OUT / "abc.log").write_text(run.stdout)
    print(run.stdout.strip())
    # ABC also exits with code zero when it finds a counterexample.
    require("Networks are equivalent" in run.stdout, "equivalence not proved")
    print(f"PASS {outputs} output bits and {len(order)} next-state bits")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("netlist", type=Path)
    p.add_argument("liberty", type=Path)
    p.add_argument("sources", type=Path, nargs="+")
    args = p.parse_args()
    for path in [args.netlist, args.liberty, *args.sources]:
        require(path.is_file(), f"missing file {path}")
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=OUT) as work:
        prove(args, Path(work))
