#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Device for the verified tree program and the fixed Wasm evaluator."""
from __future__ import annotations
import argparse
import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from struct import pack

from boot import (ROM, REPORT, SEAL, Capacity, Image, StorageFault, BootTimeout,
                  catalogue, confirm, ensure, finish)
from sable import Bus, Function, Memory, I32

EVALUATOR = "ec0895d49ae2fce61ff1ee3c3791b17314befc2f04574bbb8c7cffd3ba370844"
PROGRAM = "89b02fb0b6468818e7fba0fd65a5c8320cf111a568fcccd79bfdf510f492e2f8"
BUDGET = 8 << 20
OUTPUT = 2 + 6 * 65536
U, Q, P, B = ct.c_uint32, ct.c_uint64, ct.c_void_p, ct.c_char_p


def frozen(name, expected):
    binary = (ROM / name).read_bytes()
    ensure(sha256(binary).hexdigest() == expected, f"changed {name}")
    return binary


@lru_cache
def library():
    lib = ct.CDLL(str(ROM.parent / "build/tree/store.so"))
    lib.tree_open.argtypes = [ct.POINTER(P), B, U, B, U, U, B, U, U]
    lib.tree_close.argtypes = [P]
    lib.tree_close.restype = None
    lib.tree_move.argtypes = [P, U]
    lib.tree_profile.argtypes = [P, B, U, Q]
    lib.tree_result.argtypes = [P, ct.POINTER(U), U]
    lib.tree_stats.argtypes = [P, ct.POINTER(Q)]
    lib.tree_stats.restype = None
    return lib


def check(tag):
    if tag == -2:
        raise Capacity("tree store exhausted")
    if tag == -3:
        raise BootTimeout("control-table profiling limit")
    ensure(tag >= 0, "invalid tree operation or result")
    return tag


@dataclass(frozen=True)
class Stats:
    moves: int
    depth: int
    nodes: int
    collections: int


class Store:
    def __init__(self, code, count, catalog, budget=BUDGET):
        ensure(0 < budget < 2**32 and 0 <= count < 2**32 and
               len(code) <= 1 << 20 and len(catalog) <= 1 << 20, "tree input size")
        program = frozen("prepare.rom", PROGRAM)
        self.api = library()
        self.obj = P()
        check(self.api.tree_open(ct.byref(self.obj), program, len(program), code, len(code),
                                 count, catalog, len(catalog), budget))

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.api.tree_close(self.obj)
        self.obj = None

    def move(self, op):
        ensure(self.obj and 0 <= op < 256, "closed or invalid tree access")
        return check(self.api.tree_move(self.obj, op))

    def stats(self):
        ensure(self.obj, "closed tree store")
        out = (Q * 4)()
        self.api.tree_stats(self.obj, out)
        return Stats(*out)

    def output(self):
        ensure(self.obj, "closed tree store")
        out = (U * OUTPUT)()
        size = check(self.api.tree_result(self.obj, out, len(out)))
        return out[:size]


def evaluator(store):
    """Descriptors and segments for boot/eval.wasm only."""
    code = frozen("eval.wasm", EVALUATOR)
    m = Image(code)
    word = bytes([I32])
    m.types = [(word, word), (b"", word)]
    for t in m.types:
        m.type_id(t)
    m.functions = [Function(m.types[0], callback=store.move), Function(m.types[1], m, 67, 1)]
    m.ids = {fn: i for i, fn in enumerate(m.functions)}
    m.memory = Memory(1, 1)
    m.memory.data.update(enumerate(code[100:205]))
    m.memory.data.update(enumerate(code[211:], 256))
    m.blocks[67] = 88 | (87 << 32)
    return m


class Port(Bus):
    """Bootstrap capability. No access to any guest instance."""
    def __init__(self, module, entry):
        super().__init__(module, entry)
        self.pending = False
        self.active = True

    def read(self, space, addr, size):
        ensure(self.active, "revoked evaluator")
        if space in (2, 3):
            ensure(0 <= addr < 3 and size == 8, "evaluator stack bounds")
        if space == 10:
            ensure(self.pending, "empty evaluator mailbox")
            self.pending = False
        ensure(space in (0, 1, 2, 3, 4, 6, 9) or (space, addr, size) == (10, 0, 8),
               "unexpected evaluator read")
        return super().read(space, addr, size)

    def write(self, space, addr, size, value):
        ensure(self.active, "revoked evaluator")
        if space == 10:
            ensure(not self.pending and (addr, size, value) == (0, 8, 196610),
                   "unexpected evaluator request")
            self.pending = True
        else:
            ensure(space in (2, 3) and 0 <= addr < 3 and size == 8, "evaluator stack bounds")
        return super().write(space, addr, size, value)

    def result(self):
        ensure(not self.pending, "unread evaluator reply")
        return super().result()


def profile(code, count=0, catalog=b"", *, budget=BUDGET, fuel=1 << 38):
    """Fast storage-only measurement. This does not clock the processor."""
    ensure(0 <= fuel < 2**64, "fuel")
    with Store(code, count, catalog, budget) as store:
        table = evaluator(store).memory.data
        image = bytes(table.get(i, 0) for i in range(353))
        check(store.api.tree_profile(store.obj, image, len(image), fuel))
        return store.output(), store.stats()


def proposal(code, output):
    """Serialize the returned words into the checked receipt format."""
    ensure(output, "no result")
    reason = output[0]
    if reason:
        ensure(len(output) == 1 and reason <= 6, "rejection shape")
        result = None
        report = REPORT.pack(reason, 0, 0, 0, len(code))
        records = b""
    else:
        ensure(len(output) >= 2 and len(output) % 6 == 2, "journal shape")
        result = (len(output) - 2) // 6
        report = REPORT.pack(SEAL, 0, result, output[1], len(code))
        records = pack(f"<{6 * result}I", *output[2:])
    return result, report, records


def journal(code, objects, catalog, output, checks=None):
    """Keep the one-shot, delayed-publication protocol of boot.Controller."""
    result, report, records = proposal(code, output)
    if checks is not None and output[0] != 6:
        checks[confirm(code, len(objects), catalog, result, report, records)] += 1
    return finish(code, objects, result, report, lambda _: records)


def run_loader(sim, code, objects, catalog):
    with Store(code, len(objects), catalog) as store:
        port = Port(evaluator(store), 1)
        try:
            ensure(sim._drive(port, loader=True) == 0, "evaluator return")
        finally:
            port.active = False
        sim.tree_stats = store.stats()
        output = store.output()
    return journal(code, objects, catalog, output,
                   sim.checked_reports if sim.checked_boot else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Profile tree storage without clocking the CPU")
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    stream, items = catalogue(None)
    for path in args.paths:
        words, stats = profile(path.read_bytes(), len(items), stream)
        print(f"{path} reason={words[0]} words={len(words)} {stats}")
