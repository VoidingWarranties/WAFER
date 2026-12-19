#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Propose a lossless encoding of the powered structural Verilog."""
from catalog import forms
from embed import pack
from evidence import blocks, header, payload
from netlist import PORTS, POWER, DECL, ROW, insist


def encode(args, nets, devices, graph):
    data = args.netlist.read_bytes()
    text = data.decode("ascii")
    spans = {m[1]: (m.start(1), len(m[1]), 1) for m in DECL.finditer(text)}
    spans.update({m[2]: (m.start(2), len(m[2]), 0) for m in ROW.finditer(text)})
    labels = sorted(spans)
    names = PORTS + labels
    ids = {n: i for i, n in enumerate(names)}
    insist(len(names) == len(ids) < (1 << 20), "invalid symbol set")
    def span(s):
        offset, n, wire = spans[s]
        insist(offset < 2**32 and 0 < n < 256, "invalid name span")
        return offset | n << 32 | wire << 40

    catalog = {c: idx + 1 for idx, c in enumerate(forms())}
    qmap = {graph.flops[label]: q for k, label, q in graph.wires if k == "q" and label in graph.flops}
    rows = []
    for i, d in enumerate(devices):
        alias = d.kind == "assign"
        tag = 0 if alias else catalog[d.kind, d.inputs, d.output, d.function]
        name = 0 if alias else ids[d.name]
        if not alias:
            wanted = list(d.inputs) + [k for k in POWER if k in d.ports] + ([d.output] if d.output else [])
            insist(list(d.ports) == wanted, d.kind + " connection order")
        dst = ids[d.dst] if d.dst else 0
        a = tag | name << 10 | dst << 30 | qmap.get(i, 0) << 50
        pins = [ids[x] for x in d.src]
        insist(len(pins) <= 6, "more than six input terminals")
        rows.extend([a, pack(*pins[:3]), pack(*pins[3:])])
    root = args.out
    payload(root, "bytes", (int.from_bytes(data[i:i + 7], "little") for i in range(0, len(data), 7)))
    payload(root, "dictionary", (span(label) for label in labels))
    payload(root, "signals", (ids[n] for n in nets[len(PORTS):]))
    payload(root, "placements", rows)
    payload(root, "indices", sorted(qmap) + graph.sequence)
    with (root / "PowerData.v").open("w") as f:
        header(f, arrays=False)
        blocks(f, root, ["bytes", "dictionary", "signals", "placements", "indices"])
        print(f"Definition extent := {len(data)}%uint63.", file=f)
    print(f"{len(data)} bytes, {len(nets)} nets and {len(devices)} statements, {len(qmap)} D inputs")
