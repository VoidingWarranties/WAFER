#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Optional cycle-exact diagnostic against the pre-Kôika Git snapshot.

Compare all pins and all D inputs for arbitrary matching register states,
including illegal states. Replace every X in inferred task muxes with its
own arbitrary primary input. Missing bits and unexpected storage fail.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

TOP = "tt_um_wasm1_wafer"
ROOT = Path("build/rocq")
REFERENCE = "5651a31679f816ec8b1ce410a7d3b9c7f44621e3"
OUT = ROOT / "cec"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def yosys(name, script):
    subprocess.run(["yosys", "-ql", str(OUT / f"{name}.log"), "-p", script], check=True)


def read(label, sources):
    path = OUT / (label + ".json")
    yosys(label, f"read_verilog {' '.join(sources)}; hierarchy -check -top {TOP}; "
                 f"proc -norom; flatten; opt_clean; check -assert; write_json {path}")
    return json.loads(path.read_text())["modules"][TOP]


def historical_core():
    """Materialize only the four reference blobs, without checking out a branch."""
    with TemporaryDirectory(dir=OUT) as directory:
        files = []
        for name in ("integer.v", "float.v", "numeric.v", "project.v"):
            blob = f"{REFERENCE}:src/{name}"
            result = subprocess.run(["git", "cat-file", "blob", blob], stdout=subprocess.PIPE)
            if result.returncode:
                raise SystemExit(f"Missing historical source {blob}. Run this optional check "
                                 f"in a full clone or run 'git fetch origin {REFERENCE}'.")
            path = Path(directory) / name
            # The pre-Kôika reference used the original top-level identifier.
            path.write_bytes(result.stdout.replace(b"tt_um_wasm1_sable", TOP.encode()))
            files.append(str(path))
        print(f"Comparing with Git revision {REFERENCE}", flush=True)
        return read("old", files)


def cut(module):
    qd = {}
    for key, cell in list(module["cells"].items()):
        kind = cell["type"]
        if kind == "$scopeinfo":
            del module["cells"][key]
        elif kind == "$dff":
            ports = cell["connections"]
            require(ports["CLK"] == module["ports"]["clk"]["bits"] and
                    int(cell["parameters"]["CLK_POLARITY"], 2) == 1, "unexpected clock")
            for q, d in zip(ports["Q"], ports["D"], strict=True):
                require(isinstance(q, int) and q not in qd, "duplicate or constant Q")
                qd[q] = d
            del module["cells"][key]
    require(len(qd) == 623, f"unexpected register bit count {len(qd)}")
    return qd


def align(gold, impl):
    left, right = cut(gold), cut(impl)
    order = []
    for name, net in sorted(impl["netnames"].items()):
        if name.startswith("w") and name[1:].isdigit():  # temporaries can alias Q slices
            continue
        if name.startswith("$") or not net["bits"] or not all(b in right for b in net["bits"]):
            continue
        other = "numeric." + name[4:] if name.startswith("num_") else name
        for bit, (lq, rq) in enumerate(zip(gold["netnames"][other]["bits"], net["bits"], strict=True)):
            order.append((name, bit, lq, rq))
    require(len(order) == len(left) and {o[2] for o in order} == left.keys()
            and {o[3] for o in order} == right.keys(), "non-bijective state correspondence")
    with (OUT / "bits.tsv").open("w") as output:
        for i, (name, bit, _, _) in enumerate(order):
            print(i, name, bit, sep="\t", file=output)
    for module, pairs, col in ((gold, left, 2), (impl, right, 3)):
        bits = [o[col] for o in order]
        module["ports"]["state_in"] = dict(direction="input", bits=bits)
        module["ports"]["state_out"] = dict(direction="output", bits=[pairs[b] for b in bits])


def expose(module, minimum=0):
    # allocate fresh Yosys integer ids, even when a module only needs
    # matching unused inputs to share the other side's valuation
    signals = [net["bits"] for net in module["ports"].values()]
    signals += [bs for c in module["cells"].values() for bs in c["connections"].values()]
    highest = max(x for bs in signals for x in bs if isinstance(x, int))
    count = 0
    for bs in signals:
        for i, value in enumerate(bs):
            if value == "x":
                count += 1
                bs[i] = highest + count
            require(bs[i] != "z", "unexpected tri-state")
    total = max(count, minimum)
    if total:
        module["ports"]["unconstrained"] = dict(direction="input",
            bits=list(range(highest+1, highest+total+1)))
    return count


def compile_aig(label, module):
    module["ports"] = dict(sorted(module["ports"].items()))
    module["netnames"] = {name: dict(hide_name=0, bits=p["bits"], attributes={})
                          for name, p in module["ports"].items()}
    path = OUT / (label + ".json")
    path.write_text(json.dumps(dict(modules={label: module})))
    yosys(label, f"read_json {path}; hierarchy -check -top {label}; check -assert; "
                 f"opt -full -noff; techmap; opt -full -noff; aigmap; check -assert; "
                 f"write_aiger -symbols {OUT}/{label}.aig")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true", help="swap two next-state outputs")
    parser.add_argument("--candidate", choices=["src/wafer.v", str(ROOT / "wafer.v")],
                        default=str(ROOT / "wafer.v"))
    args = parser.parse_args()
    abc = shutil.which("yosys-abc") or shutil.which("berkeley-abc")
    require(abc, "missing ABC")
    OUT.mkdir(parents=True, exist_ok=True)
    gold = historical_core()
    impl = read("new", [args.candidate])
    align(gold, impl)
    n = expose(gold)
    require(expose(impl, n) == 0, "X in generated design")
    def signature(module):
        return {name: (p["direction"], len(p["bits"])) for name, p in module["ports"].items()}
    require(signature(gold) == signature(impl), "port mismatch")
    require(sum(w for d,w in signature(gold).values() if d == "output") == 623+24,
            "pin count mismatch")
    print(f"Quantifying {n} independent X inputs from the reference", flush=True)
    if args.mutate:
        bits = impl["ports"]["state_out"]["bits"]
        bits[0], bits[1] = bits[1], bits[0]
    label = "swapped" if args.mutate else "impl"
    compile_aig("gold", gold)
    compile_aig(label, impl)
    result = subprocess.run([abc, "-c", f"cec -T 300 gold.aig {label}.aig"], cwd=OUT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    (OUT / (label + "-abc.log")).write_text(result.stdout)
    if args.mutate:
        require("NOT EQUIVALENT" in result.stdout and "state_out" in result.stdout,
                f"expected concrete state counterexample, got {result.stdout[:500]}")
        print("PASS swapped next-state bits yielded a counterexample")
    else:
        require("Networks are equivalent" in result.stdout, result.stdout[:800])
        print("PASS 623 D inputs and 24 output bits")


if __name__ == "__main__":
    main()
