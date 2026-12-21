"""Validated Wasm 1.0 module loader and reference byte-bus backing store.

All values in this API, including floats, are unsigned bit patterns. The loader
never calculates an instruction result. It links imports, installs segments
and records block boundaries. Runtime state changes come from bus writes.
"""
# SPDX-License-Identifier: Apache-2.0
from dataclasses import dataclass, field
from pathlib import Path
import subprocess

MVP = ["--disable-" + feature for feature in (
    "saturating-float-to-int", "sign-extension", "simd", "multi-value",
    "bulk-memory", "reference-types")]
I32, I64, F32, F64 = 0x7f, 0x7e, 0x7d, 0x7c
MASK = 0xffffffff
TRAPS = {
    1: "unreachable", 2: "integer divide by zero", 3: "integer overflow",
    4: "invalid conversion to integer or integer overflow",
    5: "out of bounds memory access", 6: "undefined element or uninitialized element",
    7: "indirect call type mismatch", 8: "invalid instruction or immediate",
    9: "stack exhausted", 10: "external fault",
}


class ValidationError(ValueError):
    pass


class LinkError(ValueError):
    pass


class Trap(Exception):
    def __init__(self, code):
        self.code = code
        super().__init__(TRAPS[code])


def validate(binary):
    # WABT is the type checker. Require validation even for caller-supplied bytes.
    p = subprocess.run(["wasm-validate", *MVP, "--no-debug-names",
                        "--ignore-custom-section-errors", "-"],
                       input=binary, capture_output=True)
    if p.returncode:
        raise ValidationError(p.stderr.decode(errors="replace"))


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        start = self.pos
        self.pos += n
        if self.pos > len(self.data):
            raise ValidationError("truncated input")
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def leb(self, signed=False):
        result = shift = 0
        while True:
            b = self.byte()
            result |= (b & 127) << shift
            shift += 7
            if b < 128:
                return result - (1 << shift) if signed and b & 64 else result

    def vector(self):
        return self.take(self.leb())

    def name(self):
        return self.vector().decode()

    def limits(self):
        flags = self.byte()
        if flags > 1:
            raise ValidationError("non-MVP limits")
        return self.leb(), self.leb() if flags else None

    def expect(self, n):
        if self.byte() != n:
            raise ValidationError(f"expected 0x{n:02x} at {self.pos-1}")


@dataclass(eq=False)
class Function:
    signature: tuple
    owner: object = None
    entry: int = 0
    locals: int = 0
    callback: object = None


@dataclass
class Global:
    kind: int
    mutable: int
    value: int


@dataclass
class Memory:
    size: int
    maximum: int | None
    data: dict = field(default_factory=dict)


@dataclass
class Table:
    size: int
    maximum: int | None
    elements: dict = field(default_factory=dict)


def match_limits(obj, kind, limits):
    low, high = limits
    return (isinstance(obj, kind) and obj.size >= low and
            (high is None or (obj.maximum is not None and obj.maximum <= high)))


def mask(kind):
    return MASK if kind in (I32, F32) else (1 << 64) - 1


class Module:
    """One module instance. Call start (if any) once before using exports."""
    def __init__(self, binary, imports=None):
        if isinstance(binary, (str, Path)):
            binary = Path(binary).read_bytes()
        self.code = bytes(binary)
        validate(self.code)
        if len(self.code) > MASK:
            raise OverflowError("code offsets must fit in 32 bits")
        self.types, self.functions, self.globals = [], [], []
        self.type_ids, self.exports, self.blocks = {}, {}, {}
        self.table = self.memory = self.start = None
        self._bodies = []
        self._segments = []
        r = Reader(self.code)
        if r.take(8) != b"\0asm\1\0\0\0":
            raise ValidationError("not a version 1 binary")
        while r.pos < len(binary):
            section = r.byte()
            size = r.leb()
            end = r.pos + size
            if section == 0:
                # Custom payloads are opaque. Their UTF-8 names and u32
                # lengths still have to be well-formed, even for "name".
                custom = Reader(r.take(size))
                n = custom.leb()
                if custom.pos > 5 or n > MASK:
                    raise ValidationError("invalid custom section name length")
                try:
                    custom.take(n).decode("utf-8")
                except UnicodeDecodeError as e:
                    raise ValidationError("invalid custom section name") from e
            elif section == 8:
                self.start = r.leb()
            elif 1 <= section <= 11:
                for i in range(r.leb()):
                    self._item(r, section, i, imports or {})
            else:
                raise ValidationError("non-MVP section")
            if r.pos != end:
                raise ValidationError("section size mismatch")
        self.ids = {f: i for i, f in enumerate(self.functions)}
        for f in self.functions:
            self._check_capacity(f)
        # Check every segment before modifying any imported store.
        for obj, offset, values in self._segments:
            if offset + len(values) > obj.size * (65536 if isinstance(obj, Memory) else 1):
                raise LinkError("segment does not fit")
        for obj, offset, values in self._segments:
            dest = obj.data if isinstance(obj, Memory) else obj.elements
            dest.update(enumerate(values, offset))
        self._segments.clear()

    @staticmethod
    def _check_capacity(f):
        if len(f.signature[0]) > 65535 or f.locals > 32767:
            raise OverflowError("function exceeds hardware frame capacity")

    def _item(self, r, s, i, imports):
        if s == 1:
            r.expect(0x60)
            sig = (r.vector(), r.vector())
            if len(sig[1]) > 1 or any(t not in (I32, I64, F32, F64) for t in b''.join(sig)):
                raise ValidationError("non-MVP function signature")
            self.types.append(sig)
            self.type_id(sig)
        elif s == 2:
            module, name, kind = r.name(), r.name(), r.byte()
            obj = imports.get(module, {}).get(name)
            if kind == 0:
                sig = self.types[r.leb()]
                if isinstance(obj, Function) and obj.signature == sig:
                    self.functions.append(obj)
                    return
            elif kind == 1:
                r.expect(0x70)
                if match_limits(obj, Table, r.limits()):
                    self.table = obj
                    return
            elif kind == 2:
                if match_limits(obj, Memory, r.limits()):
                    self.memory = obj
                    return
            elif kind == 3:
                if isinstance(obj, Global) and (obj.kind, obj.mutable) == (r.byte(), r.byte()):
                    self.globals.append(obj)
                    return
            raise LinkError(f"missing or incompatible import {module!r}.{name!r}")
        elif s == 3:
            f = Function(self.types[r.leb()], self)
            self.functions.append(f)
            self._bodies.append(f)
        elif s == 4:
            r.expect(0x70)
            self.table = Table(*r.limits())
        elif s == 5:
            self.memory = Memory(*r.limits())
        elif s == 6:
            self.globals.append(Global(r.byte(), r.byte(), self._const(r)))
        elif s == 7:
            name, kind, index = r.name(), r.byte(), r.leb()
            self.exports[name] = (self.functions, [self.table], [self.memory], self.globals)[kind][index]
        elif s in (9, 11):
            if r.leb() != 0:
                raise ValidationError("only active segments for index zero")
            offset = self._const(r)
            if s == 9:
                self._segments.append((self.table, offset,
                                       [self.functions[r.leb()] for _ in range(r.leb())]))
            else:
                self._segments.append((self.memory, offset, r.vector()))
        elif s == 10:
            f = self._bodies[i]
            length = r.leb()
            end = r.pos + length
            for _ in range(r.leb()):
                f.locals += r.leb()
                if r.byte() not in (I32, I64, F32, F64):
                    raise ValidationError("non-numeric local")
            f.entry = r.pos
            self._scan(r, end, f.signature[1])

    def _const(self, r):
        op = r.byte()
        if op == 0x23:
            value = self.globals[r.leb()].value
        elif op in (0x41, 0x42):
            value = r.leb(True) & mask(I32 if op == 0x41 else I64)
        elif op in (0x43, 0x44):
            value = int.from_bytes(r.take(4 if op == 0x43 else 8), "little")
        else:
            raise ValidationError("non-MVP constant")
        r.expect(0x0b)
        return value

    def _scan(self, r, end, returns):
        # Keep original bytes and PC offsets, including nonminimal LEB encodings.
        stack = []
        labels = [returns[0] if returns else 0x40]
        while r.pos < end:
            at = r.pos
            op = r.byte()
            if op in (2, 3, 4):
                result_type = r.byte()
                if result_type not in (0x40, I32, I64, F32, F64):
                    raise ValidationError("non-MVP block type")
                stack.append([at, None])
                labels.append(0x40 if op == 3 else result_type)
            elif op == 5:
                stack[-1][1] = r.pos
            elif op == 11:
                if stack:
                    labels.pop()
                    start, alt = stack.pop()
                    self.blocks[start] = r.pos | ((alt or at) << 32)
            elif op in (12, 13, 16, 32, 33, 34, 35, 36, 65, 66):
                r.leb()
            elif op == 14:
                # Wasm 1.0 requires identical label types even after
                # unreachable. Newer validators can accept mixed targets
                # when the branch value has a polymorphic stack type.
                target_type = None
                for _ in range(r.leb() + 1):
                    depth = r.leb()
                    if depth >= len(labels):
                        raise ValidationError("invalid br_table target")
                    actual = labels[-1-depth]
                    if target_type is not None and target_type != actual:
                        raise ValidationError("br_table label type mismatch")
                    target_type = actual
            elif op == 17:
                r.leb()
                r.expect(0)
            elif 0x28 <= op <= 0x3e:
                r.leb()
                r.leb()
            elif op in (63, 64):
                r.expect(0)
            elif op in (67, 68):
                r.take(4 if op == 67 else 8)
            elif op not in (0, 1, 15, 26, 27) and not 0x45 <= op <= 0xbf:
                raise ValidationError(f"non-MVP opcode 0x{op:02x}")
        if r.pos != end or stack:
            raise ValidationError("bad expression length")

    def type_id(self, sig):
        return self.type_ids.setdefault(sig, len(self.type_ids))

    def function_id(self, f):
        # A shared imported table may contain a function from another module.
        if f not in self.ids:
            self._check_capacity(f)
            self.ids[f] = len(self.functions)
            self.functions.append(f)
        return self.ids[f]


class Bus:
    """Fresh stacks and entry selector for a call. Module state persists."""
    def __init__(self, module, entry, args=(), external=None):
        self.m = module
        if isinstance(entry, str):
            entry = module.exports[entry]
        if isinstance(entry, Function):
            entry = module.function_id(entry)
        self.entry = entry
        self.params, self.returns = module.functions[entry].signature
        if len(args) != len(self.params):
            raise ValueError(f"expected {len(self.params)} arguments")
        self.values = {i: v & mask(self.params[i]) for i, v in enumerate(args)}
        self.control = {}
        self.external = external
        self.reply = 0

    def result(self):
        return self.values[0] if self.returns else None

    def read(self, space, addr, size):
        m = self.m
        if space == 0:
            if addr == 0:
                return self.entry | ((m.table.size if m.table else 0) << 32)
            if addr == 1:
                if not m.memory:
                    return 0
                cap = m.memory.maximum
                return m.memory.size | ((65536 if cap is None else cap) << 32)
        if space == 1:
            code = m.code[addr:addr+size]
            if len(code) != size:
                raise IndexError("code read out of bounds")
            return int.from_bytes(code, "little")
        if space == 2:
            return self.values[addr]
        if space == 3:
            return self.control[addr]
        if space == 4:
            if addr + size > m.memory.size * 65536:
                raise IndexError("memory read out of bounds")
            return sum(m.memory.data.get(addr+i, 0) << (8*i) for i in range(size))
        if space == 5:
            return m.globals[addr].value
        if space == 6:
            f = m.functions[addr]
            params, results = f.signature
            pc = f.entry if f.owner is m else 0
            return pc | (len(params) << 32) | (f.locals << 48) | (len(results) << 63)
        if space == 7:
            return m.type_id(m.types[addr])
        if space == 8:
            if addr >= m.table.size:
                raise IndexError("table read out of bounds")
            f = m.table.elements.get(addr)
            return MASK if not f else m.function_id(f) | (m.type_id(f.signature) << 32)
        if space == 9:
            return m.blocks[addr]
        if space == 10:
            return self.reply
        raise ValueError((space, addr, size))

    def write(self, space, addr, size, value):
        m = self.m
        if space == 0 and addr == 1 and size == 4:
            if not m.memory.size <= value <= self.read(0, 1, 8) >> 32:
                raise ValueError("invalid grow")
            m.memory.size = value
        elif space == 2:
            self.values[addr] = value
        elif space == 3:
            self.control[addr] = value
        elif space == 4:
            if addr + size > m.memory.size * 65536:
                raise IndexError("memory write out of bounds")
            m.memory.data.update(enumerate(value.to_bytes(size, "little"), addr))
        elif space == 5:
            if not m.globals[addr].mutable:
                raise ValueError("write to immutable global")
            m.globals[addr].value = value
        elif space == 10:
            f = m.functions[addr]
            args = [self.values[i] for i in range(value & 65535, (value >> 16) & 65535)]
            if f.callback:
                answer = f.callback(*args)
            elif self.external:
                answer = self.external(f, args)
            else:
                raise Trap(10)
            self.reply = answer & mask(f.signature[1][0]) if f.signature[1] else 0
        else:
            raise ValueError((space, addr, size, value))
