"""Build the reviewed ROM descriptors offline. Never parse the guest here."""
# SPDX-License-Identifier: Apache-2.0
from hashlib import sha256
import json
from pathlib import Path
import sys

from wafer import I32, Module


def freeze(path):
    m = Module(path)
    assert m.start is None and all(f.owner is m for f in m.functions)
    assert not m.table.elements and m.exports["memory"] is m.memory
    assert m.exports["prepare"].signature == (bytes([I32]*3), bytes([I32]))
    ports = {k: m.exports[k] for k in ("report", "candidate", "catalog", "journal")}
    assert all(g.kind == I32 and not g.mutable for g in ports.values())
    spans = sorted((g.value, g.value+n) for g, n in zip(ports.values(),
                                                       (20, 1 << 20, 1 << 20, 24 << 16)))
    prev = max(m.memory.data, default=-1) + 1
    for low, high in spans:
        assert prev <= low < high <= m.memory.size*65536
        prev = high
    first = min(m.memory.data)
    last = max(m.memory.data)
    data = bytes(m.memory.data.get(i, 0) for i in range(first, last+1))
    return dict(version=1, sha256=sha256(m.code).hexdigest(),
                types=[[ps.hex(), rs.hex()] for ps, rs in m.types],
                functions=[[m.types.index(f.signature), f.entry, f.locals] for f in m.functions],
                globals=[[g.kind, g.mutable, g.value] for g in m.globals],
                table=[m.table.size, m.table.maximum],
                memory=[m.memory.size, m.memory.maximum], data=[first, data.hex()],
                blocks=[[pc, v & 0xffffffff, v >> 32] for pc, v in sorted(m.blocks.items())],
                ports={k: v.value for k, v in ports.items()}, entry=m.ids[m.exports["prepare"]])


if __name__ == "__main__":
    image = freeze(sys.argv[1])
    Path(sys.argv[2]).write_text(json.dumps(image, sort_keys=True) + "\n")
