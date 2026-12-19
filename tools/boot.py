"""Isolated boot and handoff for Sable's pin-level store controller.

Boot uses the fixed ROM on the core. Optional checked mode independently
compares its full output against the extracted Rocq checker before handoff.
"""
# SPDX-License-Identifier: Apache-2.0
from dataclasses import dataclass
from hashlib import sha256
import json
import subprocess
from pathlib import Path
from struct import Struct

from sable import (Bus, Function, Global, Memory, Module, Table, Trap, MASK,
                   ValidationError, LinkError, I32, I64, F32, F64, mask)


class Malformed(ValidationError):
    pass


class Invalid(ValidationError):
    pass


class Unlinked(LinkError):
    pass


class SegmentBounds(LinkError):
    pass


class Capacity(OverflowError):
    pass


class StorageFault(RuntimeError):
    pass


class BootTimeout(TimeoutError):
    """The supervisor stopped the loader before receiving its final status."""


class StackLimit(Capacity):
    """The processor reported status 9 while executing the loader."""


class Disagreement(StorageFault):
    """A completed boot did not match the independent reference."""


class StartTrap(Trap):
    pass


FAILURES = {1: Malformed, 2: Invalid, 3: Unlinked, 4: SegmentBounds,
            5: Capacity, 6: StorageFault}
PORTS = {"report": 20, "candidate": 1 << 20, "catalog": 1 << 20, "journal": 24 << 16}
ROM = Path(__file__).resolve().parents[1] / "boot"
# A reviewed digest binds the offline descriptors and their bytecode.
IMAGE = "f7f44fe1e512af743017d1e292ec5d1a41b3707035c19f9a07a283a1ae1c6508"
RECORD = Struct("<6I")
ROW = Struct("<9I")
REPORT = Struct("<5I")
SEAL, VOID = 0x314c4253, 0x40


def ensure(condition, what):
    if not condition:
        raise StorageFault(what)


def bounds(source, start, length):
    ensure(0 <= start <= len(source) and 0 <= length <= len(source)-start, "slice bounds")
    return source[start:start+length]


def typed(values):
    return all(t in (I32, I64, F32, F64) for t in values)


def catalogue(env):
    """Snapshot the typed namespace. Objects remain aliased by identity."""
    rows = [(mod, name, obj) for mod, fields in (env or {}).items()
            for name, obj in fields.items()]
    if len(rows) > PORTS["catalog"] // ROW.size:
        raise Capacity("too many host entries")
    data = bytearray(len(rows) * ROW.size)

    def put(blob):
        off = len(data)
        if len(blob) > PORTS["catalog"]-off:
            raise Capacity("import catalog")
        data.extend(blob)
        return off, len(blob)

    for i, (mod, name, obj) in enumerate(rows):
        names = (*put(mod.encode("utf8")), *put(name.encode("utf8")))
        if isinstance(obj, Function):
            params, results = obj.signature
            ensure(typed(params) and typed(results) and len(results) <= 1, "host signature")
            desc = (0, *put(params), results[0] if results else VOID, 0)
        elif isinstance(obj, (Table, Memory)):
            lim = MASK if isinstance(obj, Table) else 65536
            high = obj.maximum
            ensure(0 <= obj.size <= (lim if high is None else high) <= lim, "host limits")
            desc = (1 if isinstance(obj, Table) else 2, obj.size, high is not None, high or 0, 0)
        elif isinstance(obj, Global):
            ensure(typed([obj.kind]) and obj.mutable in (0, 1)
                   and 0 <= obj.value <= mask(obj.kind), "host global")
            desc = (3, obj.kind, obj.mutable, obj.value & MASK, obj.value >> 32)
        else:
            raise StorageFault("host object outside the Wasm 1.0 ABI")
        ROW.pack_into(data, ROW.size*i, *names, *desc)
    return bytes(data), tuple(row[2] for row in rows)


class Image(Module):
    """An image built only from records, with no host-side binary scan."""
    def __init__(self, code):
        self.code = code
        self.types, self.functions, self.globals = [], [], []
        self.type_ids, self.exports, self.blocks, self.ids = {}, {}, {}, {}
        self.table = self.memory = self.start = None


class BootBus(Bus):
    """Boot has no mailbox, no shared objects and a disjoint address space."""
    def __init__(self, code, catalog, count):
        desc = (ROM / "prepare.json").read_bytes()
        ensure(sha256(desc).hexdigest() == IMAGE, "boot descriptors changed")
        frozen = json.loads(desc)
        m = Image((ROM / "prepare.wasm").read_bytes())
        ensure(sha256(m.code).hexdigest() == frozen["sha256"], "boot bytes changed")
        for params, results in frozen["types"]:
            sig = bytes.fromhex(params), bytes.fromhex(results)
            m.types.append(sig)
            m.type_id(sig)
        for t, pc, n in frozen["functions"]:
            m.functions.append(Function(m.types[t], m, pc, n))
        m.ids = {f: i for i, f in enumerate(m.functions)}
        m.globals = [Global(*g) for g in frozen["globals"]]
        m.blocks = {pc: end | (alt << 32) for pc, end, alt in frozen["blocks"]}
        m.memory = Memory(*frozen["memory"])
        m.table = Table(*frozen["table"])
        off, data = frozen["data"]
        m.memory.data.update(enumerate(bytes.fromhex(data), off))
        self.ports = frozen["ports"]
        for field, blob in (("candidate", code), ("catalog", catalog)):
            if len(blob) > PORTS[field]:
                raise Capacity(field)
            m.memory.data.update(enumerate(blob, self.ports[field]))
        self.active = True
        super().__init__(m, frozen["entry"], (len(code), count, len(catalog)))

    def read(self, space, addr, size):
        ensure(self.active and space != 10, "unauthorized boot read")
        return super().read(space, addr, size)

    def write(self, space, addr, size, value):
        ensure(self.active and space in (2, 3, 4, 5), "unauthorized boot write")
        if space == 4:
            for field in ("candidate", "catalog"):
                off = self.ports[field]
                ensure(addr >= off+PORTS[field] or addr+size <= off, "sealed snapshot")
        return super().write(space, addr, size, value)

    def copy_out(self, field, size):
        ensure(not self.active and 0 <= size <= PORTS[field], "staging bounds")
        off = self.ports[field]
        return bytes(self.m.memory.data.get(off+i, 0) for i in range(size))


@dataclass(frozen=True)
class Journal:
    code: bytes
    objects: tuple
    start: int
    records: bytes


def finish(code, objects, result, report, copy_journal):
    status, position, count, start, length = REPORT.unpack(report)
    if result is None:
        exc = FAILURES.get(status, StorageFault)
        raise exc(f"boot rejected at byte {position} (reason {status})")
    ensure(status == SEAL and count == result and length == len(code)
           and count <= PORTS["journal"]//RECORD.size, "unsealed output")
    records = copy_journal(count*RECORD.size)
    ensure(len(records) == count*RECORD.size, "truncated journal")
    return Journal(code, objects, start, records)


CHECKER = ROM.parent / "build" / "rocq" / "certify"
REQUEST = Struct("<5IQ")


def confirm(code, count, catalog, result, report, records):
    """Check the same frozen buffers used by finish(). Fail closed."""
    ensure(len(report) == REPORT.size and len(records) <= PORTS["journal"], "capture size")
    reason = REPORT.unpack(report)[0]
    halt = int(result is None)
    expected = 1 + reason if halt else 1
    ensure(1 <= expected <= 6 and (not halt or reason in range(1, 6)),
           "unexpected loader status")
    ensure(halt or 0 <= result < 1 << 32, "loader result width")
    head = REQUEST.pack(len(code), count, len(catalog), halt, len(records), result or 0)
    try:
        # Isolate parser stack and heap exhaustion from the controller.
        reply = subprocess.run(
            ["prlimit", "--as=1073741824", "--stack=268435456", "--", str(CHECKER)],
            input=head+code+catalog+report+records, capture_output=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise StorageFault("checker unavailable") from e
    ensure(reply.returncode == 0, "checker failed to complete")
    if reply.stdout != f"{expected}\n".encode():
        raise Disagreement("boot and reference disagree")
    return expected


def run_loader(sim, code, objects, catalog):
    bus = BootBus(code, catalog, len(objects))
    try:
        result = sim._drive(bus, loader=True)
    except Trap as e:
        if e.code == 9:
            raise StackLimit("boot stack exhausted") from e
        if 2 <= e.code <= 7:
            raise Disagreement(f"unexpected boot trap {e.code}") from e
        if e.code != 1:
            raise StorageFault(f"boot fault {e.code}") from e
        result = None
    finally:
        bus.active = False
    return readout(bus, code, objects, catalog, result,
                   sim.checked_reports if getattr(sim, "checked_boot", False) else None)


def readout(bus, code, objects, catalog, result, counters=None):
    """Freeze the journal once. Both the checker and installer see those bytes."""
    report = bus.copy_out("report", REPORT.size)
    count = REPORT.unpack(report)[2]
    records = bus.copy_out("journal", count*RECORD.size) if result is not None else b""
    if counters is not None:
        decision = confirm(code, len(objects), catalog, result, report, records)
        counters[decision] += 1
    return finish(code, objects, result, report, lambda size: records)


def materialize(j):
    """Check transport bounds and isolate records before any shared writes."""
    m = Image(j.code)
    exports, segments = {}, []

    def get(items, i):
        ensure(i < len(items) and items[i] is not None, "record index")
        return items[i]

    def host(i, kind):
        obj = get(j.objects, i)
        ensure(isinstance(obj, kind), "host type")
        return obj

    for tag, a, b, c, d, e in RECORD.iter_unpack(j.records):
        if tag == 1:
            sig = bounds(j.code, a, b), b"" if c == VOID else bytes([c])
            ensure(typed(sig[0]) and typed(sig[1]) and m.type_id(sig) == d, "type record")
            m.types.append(sig)
        elif tag == 2:
            sig = get(m.types, a)
            if d == MASK:
                ensure(0 < b < len(j.code), "entry bounds")
                f = Function(sig, m, b, c)
            else:
                f = host(d, Function)
                ensure(f.signature == sig, "function changed")
            m._check_capacity(f)
            m.functions.append(f)
        elif tag in (3, 4):
            kind = Table if tag == 3 else Memory
            high = c if b else None
            ensure(b in (0, 1) and (not b or a <= c)
                   and (tag == 3 or max(a, c) <= 65536), "limits record")
            obj = kind(a, high) if d == MASK else host(d, kind)
            ensure((obj.size, obj.maximum) == (a, high), "host limits changed")
            if tag == 3:
                ensure(m.table is None, "second table")
                m.table = obj
            else:
                ensure(m.memory is None, "second memory")
                m.memory = obj
        elif tag == 5:
            ensure(typed([a]) and b in (0, 1), "global record")
            expected = Global(a, b, c | (d << 32))
            g = expected if e == MASK else host(e, Global)
            ensure(g == expected, "host global changed")
            m.globals.append(g)
        elif tag == 6:
            name = bounds(j.code, a, b).decode("utf8")
            spaces = (m.functions, [m.table], [m.memory], m.globals)
            ensure(name not in exports and c < 4, "export record")
            exports[name] = get(spaces[c], d)
        elif tag == 7:
            ensure(a < c < b <= len(j.code) and a not in m.blocks, "block record")
            m.blocks[a] = b | (c << 32)
        elif tag == 8:
            ensure(m.memory and a+c <= m.memory.size*65536, "memory segment bounds")
            segments.append((m.memory.data, a, bounds(j.code, b, c)))
        elif tag == 9:
            ensure(m.table and a < m.table.size, "table segment bounds")
            segments.append((m.table.elements, a, (get(m.functions, b),)))
        else:
            raise StorageFault("unknown staging record")
    m.ids = {f: i for i, f in enumerate(m.functions)}
    if j.start != MASK:
        ensure(get(m.functions, j.start).signature == (b"", b""), "bad start")
        m.start = j.start
    # All validation, linking and bounds checks have completed. Preserve order
    # for overlapping writes. A subsequent trapping start cannot undo them.
    for dest, at, values in segments:
        dest.update(enumerate(values, at))
    return m, exports


class Controller:
    """One boot generation. Starting a second generation needs a fresh object."""
    def __init__(self, sim, loader=run_loader):
        self.sim = sim
        self.loader = loader
        self.phase = "fresh"

    def instantiate(self, binary, imports=None):
        ensure(self.phase == "fresh", "replayed boot")
        self.phase = "boot"
        try:
            if isinstance(binary, (str, Path)):
                binary = Path(binary).read_bytes()
            code = bytes(binary)
            if len(code) > PORTS["candidate"]:
                raise Capacity("candidate")
            catalog, objects = catalogue(imports)
            journal = self.loader(self.sim, code, objects, catalog)
            self.phase = "prepare"
            ensure(journal.code is code and journal.objects is objects, "image substitution")
            m, exports = materialize(journal)
            if m.start is not None:
                self.phase = "start"
                try:
                    self.sim.invoke(m, m.start)
                except Trap as e:
                    raise StartTrap(e.code) from e
            m.exports = exports
            self.phase = "invoke"
            return m
        except BaseException:
            self.phase = "abort"
            raise
