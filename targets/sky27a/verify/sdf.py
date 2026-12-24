#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the pin trace with extracted SDF path and interconnect delays in Icarus."""
from collections import defaultdict, deque
from decimal import Decimal
from pathlib import Path
import os
import re
import subprocess

TOP = os.environ.get("ROUTE_TOP", "tt_um_wasm1_wafer")
VIEWS = Path(os.environ.get("VIEWS", "runs/wokwi/final"))
LIB = Path(os.environ["PDK_ROOT"]) / "sky130A/libs.ref/sky130_fd_sc_hd/verilog"
OUT = Path("build/delays")


def ps(ns):
    scaled = Decimal(ns) * 1000
    if scaled != int(scaled):
        raise ValueError(f"Delay {ns} ns is finer than 1 ps")
    return int(scaled)


def read_delays(sdf):
    """Parse the unconditional path and interconnect delays written by OpenSTA."""
    text = sdf.read_text()
    if "(TIMESCALE 1ns)" not in text or "(COND " in text:
        raise ValueError("Expecting unconditional paths and nanosecond delays")
    wires, cell_arcs = {}, {}
    pairs = defaultdict(set)
    pattern = re.compile(r"\((IOPATH|INTERCONNECT) (\S+) (\S+) \(([-.\d:]+)\)(?: \(([-.\d:]+)\))?\)")
    parts = text.split("(CELL\n")
    count = 0
    for cell in parts[1:]:
        name = re.search(r'CELLTYPE "(\w+)"', cell)[1]
        inst = re.search(r"\(INSTANCE\s*(\w*)\)", cell)[1]
        for kind, start, end, rise, fall in pattern.findall(cell):
            # Use the middle value of each triple within this corner.
            delays = tuple(ps(s.split(":")[1]) for s in (rise, fall or rise))
            if kind == "INTERCONNECT":
                wires[end] = (start, *delays)
            else:
                count += 1
                # OpenSTA can emit multiple unconditional arcs for a mux
                # select or XOR input. Model the slower rise and fall to
                # avoid a last-write-wins dependency on their file order.
                key = (inst, start, end)
                old = cell_arcs.get(key, delays)
                cell_arcs[key] = tuple(map(max, old, delays))
                pairs[name].add((start, end))

    if len(wires) != text.count("(INTERCONNECT ") or count != text.count("(IOPATH "):
        raise ValueError("Missing or unsupported delay arcs")

    # Reconstruct each flip-flop clock path independently from the source
    # and compare its exact rise and fall time against simulator events.
    expected = {}
    for sink in wires:
        if not sink.endswith(".CLK"):
            continue
        pin = sink
        up = down = 0
        for _ in range(32):
            src, rise, fall = wires[pin]
            up += rise
            down += fall
            if src == "clk":
                break
            inst, port = src.split(".")
            rise, fall = cell_arcs[inst, "A", port]
            up += rise
            down += fall
            pin = inst + ".A"
        else:
            raise ValueError("Clock path fails to reach the clock input")
        flop = sink.split(".")[0]
        expected[flop] = (up, down, *cell_arcs[flop, "CLK", "Q"])
    return pairs, expected, wires, cell_arcs, count - len(cell_arcs)


def distribute_delays(wires, arcs, registers):
    """Express negative library delays with nonnegative event delays.

    Move only internal time references. Every arc u -> v gains s[v]-s[u]
    ps on both transitions. Along a path those changes telescope to zero
    between primary ports and flop pins. Reject infeasible inputs.
    """
    incoming = defaultdict(list)
    for dst, (src, up, down) in wires.items():
        incoming[dst].append((src, min(up, down)))
    for (inst, pin, out), times in arcs.items():
        incoming[inst + "." + out].append((inst + "." + pin, min(times)))
    queue = deque(incoming)
    shift = defaultdict(int)
    updates = defaultdict(int)
    while queue:
        dst = queue.popleft()
        for src, delay in incoming[dst]:
            # An earlier input reference makes this edge longer and its
            # predecessors shorter. Visit those predecessors next.
            bound = shift[dst] + delay
            if shift[src] > bound:
                if "." not in src or src.split(".")[0] in registers:
                    raise ValueError(f"Cannot move timing reference at {src}")
                shift[src] = bound
                updates[src] += 1
                if updates[src] > len(incoming):
                    raise ValueError("Invalid delay cycle")
                queue.append(src)

    def adjust(start, end, values):
        delta = shift[end] - shift[start]
        times = tuple(v + delta for v in values)
        if min(times) < 0:
            raise ValueError(f"Negative delay at {end}")
        return times

    for dst, (src, up, down) in wires.items():
        wires[dst] = (src, *adjust(src, dst, (up, down)))
    for (inst, p, q), values in arcs.items():
        arcs[inst, p, q] = adjust(inst + "." + p, inst + "." + q, values)
    return sum(bool(value) for value in shift.values())


def generate_netlist(wires, arcs):
    """Put one delayed wire at each SDF receiver and pass cell arc parameters."""
    text = (VIEWS / "nl" / (TOP + ".nl.v")).read_text()
    # Only the module declaration needs the replay bench's current name.
    text = text.replace(f"module {TOP} (", "module tt_um_wasm1_wafer (", 1)
    cell = re.compile(r"^ (sky130_fd_sc_hd__\w+) (\w+) \((.*?)\);", re.M | re.S)
    pin = re.compile(r"\.(\w+)\(([^)]*)\)")
    alias = re.compile(r"^ assign (\S+) = (\S+);", re.M)
    aliases = dict(alias.findall(text))
    nets = {}
    registers = set()
    for kind, inst, ports in cell.findall(text):
        if kind.startswith("sky130_fd_sc_hd__dfxtp_"):
            registers.add(inst + ".CLK")
        for name, net in pin.findall(ports):
            nets[inst + "." + name] = net.strip()
    clocks = {p for p in nets if p.endswith(".CLK")}
    annotated = {p for p in wires if p.endswith(".CLK")}
    if not registers or clocks != registers or annotated != registers:
        raise ValueError("SDF and routed netlist disagree on the set of register clocks")
    delays = defaultdict(list)
    for (inst, src, dst), (rise, fall) in arcs.items():
        # Balancing cells on the clock tree intentionally have no output net.
        if inst + "." + src not in nets or (
                inst + "." + dst not in nets and not inst.startswith("clkload")):
            raise ValueError(f"Missing cell path at {inst}.{src} -> {dst}")
        delays[inst].extend([f".tr_{src}_{dst}({rise/1000:.3f})",
                             f".tf_{src}_{dst}({fall/1000:.3f})"])

    # Split each output driver's net first. Its internal sinks may see
    # a different wire delay from the output port.
    inserted = []
    replace = {}
    for sink, (src, _, _) in wires.items():
        if "." not in sink and sink not in aliases:
            wire = f"timed_output_{len(replace)}"
            replace[src] = wire
            inserted.append(f" wire {wire};")
    for i, (sink, (src, rise, fall)) in enumerate(wires.items()):
        net = nets[src] if "." in src else src
        if net != (nets[sink] if "." in sink else aliases.get(sink, sink)):
            raise ValueError(f"Inconsistent SDF connection {src} -> {sink}")
        driver = replace.get(src, net)
        if "." in sink:
            wire = f"timed_input_{i}"
            replace[sink] = wire
            inserted.append(f" wire {wire};")
        else:
            wire = sink
        inserted.append(f" assign #({rise/1000:.3f},{fall/1000:.3f}) {wire} = {driver} ;")
    if not set(aliases).issubset(wires):
        raise ValueError("Continuous assignment missing from SDF")

    def instance(m):
        kind, inst, ports = m.groups()
        if not ports:  # physical-only instance with no signal pins
            return ""
        params = "#(" + ",".join(delays.pop(inst)) + ")" if inst in delays else ""

        def connect(p):
            port, net = p.groups()
            new = replace.pop(inst + "." + port, net)
            return f".{port}({new})"

        return f" {kind} {params} {inst} ({pin.sub(connect, ports)});"

    pos = cell.search(text).start()
    body = cell.sub(instance, alias.sub("", text[pos:]))
    if replace or delays:
        raise ValueError("Unconsumed delay annotations")
    (OUT / "netlist.v").write_text("`timescale 1ns/1ps\n" + text[:pos] +
                                   "\n".join(inserted) + "\n" + body)


def compile_model(pairs, registers):
    # Functional PDK models have no specify blocks. Icarus does not drive
    # the delayed D/CLK wires of $setuphold in the PDK timing models.
    # Parameterize the unconditional SDF paths in a temporary model.
    # Use static timing analysis for setup and hold checks.
    flags = ["-g2012", "-DSIM", "-DFUNCTIONAL", "-DUNIT_DELAY="]
    cell_file = OUT / "cells.v"
    subprocess.run(["iverilog", *flags, "-E", "-o", cell_file,
                    LIB / "sky130_fd_sc_hd.v"], check=True)
    library = cell_file.read_text()
    for name, paths in pairs.items():
        header = "module " + name + " "
        if library.count(header) != 1:
            raise ValueError(f"Cannot find unique module {name}")
        pos = library.index("endmodule", library.index(header))
        params, arcs = [], []
        for p, q in sorted(paths):
            params.append(f"    parameter real tr_{p}_{q}=0.0, tf_{p}_{q}=0.0;")
            arcs.append(f"    ({p} => {q}) = (tr_{p}_{q},tf_{p}_{q});")
        model = "\n".join([*params, "specify", *arcs, "endspecify", ""])
        library = library[:pos] + model + library[pos:]
    cell_file.write_text(library)

    probe = OUT / "probes.v"
    with probe.open("w") as f:
        f.write("""`timescale 1ns/1ps
module timed;
    replay bench();
""")
        for name in sorted(registers):
            f.write(f"""    initial begin
        #45;
        @(posedge bench.dut.{name}.CLK) $display("R {name} %.3f", $realtime);
        @(negedge bench.dut.{name}.CLK) $display("F {name} %.3f", $realtime);
    end
    initial begin
        #45;
        @(bench.dut.{name}.Q) $display("Q {name} %.3f %b", $realtime, bench.dut.{name}.Q);
    end
""")
        f.write("endmodule\n")
    subprocess.run(["iverilog", *flags, "-gspecify", "-Ttyp", "-s", "timed",
                    "-o", OUT / "sim", LIB / "primitives.v", cell_file, OUT / "netlist.v",
                    "test/replay.v", probe], check=True)


def replay(sdf, expected):
    name = sdf.parent.name
    log = OUT / (name + ".log")
    with log.open("w") as f:
        subprocess.run(["vvp", OUT / "sim"], check=True,
                       stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text()
    if re.search(r"warning|error|unsupported|not supported", text, re.I) or "PASS 31233 clock" not in text:
        raise ValueError(f"Inspect annotation and pin results in {log}")
    events = {}
    for match in re.finditer(r"^([RFQ]) (\S+) ([.\d]+)(?: ([01]))?$", text, re.M):
        event, reg, ns, bit = match.groups()
        events[event, reg] = (ps(ns), bit)
    for reg, (up, down, q1, q0) in expected.items():
        qtime, bit = events["Q", reg]
        model = (50000 + up, 100000 + down, 50000 + up + (q1 if bit == "1" else q0))
        observed = (events["R", reg][0], events["F", reg][0], qtime)
        if observed != model:
            raise ValueError(f"{name} {reg}: expected {model}, observed {observed} ps")
    return min(t[0] for t in expected.values()), max(t[0] for t in expected.values())


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    files = sorted((VIEWS / "sdf").glob("*/*.sdf"))
    if len(files) != 9 or len({p.parent.name for p in files}) != 9:
        raise ValueError("Expected nine distinct routed SDF corners")
    for file in files:
        paths, expected, wires, arcs, merged = read_delays(file)
        print(file.parent.name, len(wires), "interconnects,", len(arcs), "cell paths,",
              merged, "parallel entries combined", flush=True)
        negative = sum(min(values) < 0 for values in arcs.values())
        moved = distribute_delays(wires, arcs, expected)
        print(negative, "negative cell paths,", moved, "internal time references adjusted", flush=True)
        generate_netlist(wires, arcs)
        compile_model(paths, expected)
        lo, hi = replay(file, expected)
        print(f"PASS 31233 clocks, {len(expected)} register rise/fall and first Q events, clock arrival {lo}..{hi} ps",
              flush=True)
    print("PASS", len(files), "SDF corners")


if __name__ == "__main__":
    main()
