# SPDX-License-Identifier: Apache-2.0
"""Propose an ordering of a restricted OpenROAD powered netlist.

This is an untrusted producer. Implicit nets, constant literals, expressions,
escaped identifiers other than simple bit names, and implicit supplies are
not part of this grammar.
"""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
import os
from pathlib import Path
import re

TOP = os.environ.get("ROUTE_TOP", "tt_um_wasm1_wafer")
HEADER = f"""module {TOP} (clk,
    ena,
    rst_n,
    VPWR,
    VGND,
    ui_in,
    uio_in,
    uio_oe,
    uio_out,
    uo_out);
 input clk;
 input ena;
 input rst_n;
 inout VPWR;
 inout VGND;
 input [7:0] ui_in;
 input [7:0] uio_in;
 output [7:0] uio_oe;
 output [7:0] uio_out;
 output [7:0] uo_out;

"""
POWER = dict(VGND="VGND", VNB="VGND", VPB="VPWR", VPWR="VPWR")
PORTS = ["VGND", "VPWR", "clk", "ena", "rst_n"] + [
    f"{p}[{n}]" for p in ("ui_in", "uio_in", "uio_oe", "uio_out", "uo_out") for n in range(8)
]
BUS = r"[a-zA-Z_]\w*"
ID = rf"(?:{BUS}|\\{BUS}\[\d+\] )"
NET = rf"(?:{ID}|(?:ui_in|uio_(?:in|oe|out)|uo_out)\[[0-7]\])"
DECL = re.compile(rf" wire ({ID});\n")
PIN = re.compile(rf"\.(\w+)\(({NET})\)")
ROW = re.compile(rf" (sky130_(?:fd|ef)_sc_hd__\w+_\d+) ({BUS}) \(([^;]+)\);\n")
ASSIGN = re.compile(rf" assign ({NET}) = ({NET});\n")


def insist(cond, reason):
    if not cond:
        raise ValueError(reason)


def spelling(net):
    return net.removeprefix("\\").rstrip()


def model(block, name):
    pins = re.findall(r'\n        pin \("(\w+)"\) \{(.*?)\n        \}', block, re.S)
    functions = {}
    inputs = []
    for pin, body in pins:
        d = re.search(r'\n            direction : "?(input|output)"?;', body)[1]
        if d == "input":
            inputs.append(pin)
        else:
            functions[pin] = re.search(r'\n            function : "([^"]+)";', body)[1]
    if name.startswith("dfxtp_"):
        insist(set(inputs) == {"CLK", "D"} and functions == {"Q": "IQ"} and
               'clocked_on : "CLK";' in block and 'next_state : "D";' in block, name)
    elif name == "conb_1":
        insist(not inputs and functions == {"LO": "0", "HI": "1"}, name)
    else:
        for f in functions.values():
            insist(re.fullmatch(r'\(!?\w+(?:&!?\w+)*\)(?: \| \(!?\w+(?:&!?\w+)*\))*', f), f)
            insist(set(re.findall(r"\w+", f)) == set(inputs), f)
    return tuple(sorted(inputs)), functions


def library(path, used):
    text = Path(path).read_text(encoding="ascii")
    raw = dict(re.findall(r'\n    cell \("sky130_fd_sc_hd__(\w+)"\) \{(.*?)\n    \}', text, re.S))
    result = {}
    for kind in used:
        prefix, name = kind.split("__")
        if prefix == "sky130_ef_sc_hd":
            insist(name in ("decap_12", "decap_20_12", "fill_12"), kind)
            result[kind] = (), {}
        elif name in ("tapvpwrvgnd_1", "diode_2", "fill_1", "fill_2"):
            result[kind] = (("DIODE",) if name == "diode_2" else ()), {}
        else:
            result[kind] = model(raw[name], name)
    return result


@dataclass
class Device:
    kind: str
    name: str
    ports: dict
    inputs: tuple
    output: str
    function: str

    @property
    def ff(self):
        return self.function == "IQ"

    @property
    def src(self):
        return tuple(self.ports[k] for k in self.inputs)

    @property
    def dst(self):
        return self.ports.get(self.output)


def parse(path, liberty):
    text = Path(path).read_bytes().decode("ascii")
    insist(text.startswith(HEADER), "invalid module or port declaration")
    cursor = len(HEADER)
    wires = []
    while m := DECL.match(text, cursor):
        wires.append(m[1])
        cursor = m.end()
    all_nets = PORTS + wires
    insist(len(set(map(spelling, all_nets))) == len(all_nets), "duplicate wire")
    allowed = set(all_nets)
    raw = []
    ids = set()
    if text[cursor:cursor + 1] == "\n":
        cursor += 1
    while m := ROW.match(text, cursor):
        kind, name, body = m.groups()
        insist(name not in ids and name not in allowed, f"ambiguous instance {name}")
        ids.add(name)
        ports = dict(PIN.findall(body))
        insist(body == ",\n    ".join(f".{k}({v})" for k, v in ports.items()), name + " port syntax")
        insist(set(ports.values()) <= allowed, name + " undeclared net")
        raw.append((kind, name, ports))
        cursor = m.end()
    models = library(liberty, {k for k, _, _ in raw})
    devices = []
    for kind, name, ports in raw:
        inputs, functions = models[kind]
        supplies = {k: v for k, v in POWER.items() if k in ports}
        expected = dict(VGND="VGND", VPWR="VPWR") if kind.endswith("__tapvpwrvgnd_1") else POWER
        insist(supplies == expected and all(ports[k] == v for k, v in expected.items()), name + " bad supplies")
        used = set(ports) & functions.keys()
        if not used and name.startswith("clkload") and inputs == ("A",) and len(functions) == 1:
            pass  # explicit unloaded output
        else:
            insist(len(used) == min(1, len(functions)), f"{name} bad output pins")
        insist(set(ports) == set(inputs) | used | expected.keys(), f"{name} bad terminals")
        output = next(iter(used), "")
        devices.append(Device(kind, name, ports, inputs, output, functions.get(output, "")))
    while m := ASSIGN.match(text, cursor):
        dst, src = m.groups()
        insist(dst in PORTS[21:] and src in allowed, "unsupported alias")
        devices.append(Device("assign", "", {"X": dst, "A": src}, ("A",), "X", "(A)"))
        cursor = m.end()
    insist(text[cursor:] == "endmodule\n", f"unparsed at {cursor}: {text[cursor:cursor + 95]!r}")
    return all_nets, devices


def order(nets, devices):
    drivers = {p: None for p in PORTS[:21]}
    flops = {}
    for i, d in enumerate(devices):
        dst = d.dst
        if dst:
            insist(dst not in drivers, f"multiple drivers {dst}")
            drivers[dst] = i
        if d.ff:
            flops[spelling(dst)] = i
    dead = set(nets) - set(drivers)
    uses = Counter(s for d in devices for s in d.src)
    insist(not dead.intersection(uses) and not dead.intersection(PORTS), f"undriven {dead.intersection(uses)}")
    todo = deque()
    dependents = defaultdict(list)
    missing = [0] * len(devices)
    for i, d in enumerate(devices):
        if d.ff:
            continue
        for src in d.src:
            j = drivers[src]
            if j is not None and not devices[j].ff:
                missing[i] += 1
                dependents[j].append(i)
        if not missing[i]:
            todo.append(i)
    sequence = []
    clocks = {"clk"}
    while todo:
        i = todo.popleft()
        sequence.append(i)
        d = devices[i]
        if clocks.intersection(d.src) and d.dst:
            insist(d.function == "(A)" and d.kind.startswith(("sky130_fd_sc_hd__clkbuf_", "sky130_fd_sc_hd__buf_")), "gated clock")
            clocks.add(d.dst)
        for j in dependents[i]:
            missing[j] -= 1
            if not missing[j]:
                todo.append(j)
    insist(len(sequence) + len(flops) == len(devices), "logic cycle")
    for i in flops.values():
        d = devices[i]
        insist(d.ports["CLK"] in clocks and d.ports["D"] not in clocks, "wrong clock or data")
    return flops, sequence
