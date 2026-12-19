"""Drive the guarded RTL with the same private and shared storage objects."""
# SPDX-License-Identifier: Apache-2.0
import ctypes as ct
from pathlib import Path
import unittest

from boot import BootBus, REPORT, catalogue, finish, materialize
from integration import assemble
from sable import Bus, Function, Global, I32, Memory


class Rack:
    service_type = ct.CFUNCTYPE(ct.c_int, ct.c_int, ct.c_int, ct.c_uint32,
                               ct.POINTER(ct.c_uint64))

    def __init__(self, code, calls=(), imports=None, *, fault=None, reject=False):
        self.code = code
        packed, self.objects = catalogue(imports)
        self.boot = self.bus = BootBus(code, packed, len(self.objects))
        self.bank = 0
        self.fault, self.reject = fault, reject
        self.calls, self.results, self.events = iter(calls), [], []
        self.instance = self.exports = self.error = None

    def serve(self, bank, header, address, value):
        try:
            if bank == 3:
                assert self.bank == 0 and self.boot.active
                self.events.append("prepare")
                self.boot.active = False
                if self.reject:
                    return 0
                journal = finish(self.code, self.objects, self.boot.result(),
                                 self.boot.copy_out("report", REPORT.size),
                                 lambda n: self.boot.copy_out("journal", n))
                m, self.exports = materialize(journal)
                self.instance = m
                self.bank = 1
                if m.start is not None:
                    self.events.append("start")
                    self.bus = Bus(m, m.start)
                    return 2
                return 1
            if bank == 4:
                assert not self.boot.active and self.instance is not None
                if header:
                    assert self.bank == 2
                    self.results.append((address, None if address else self.bus.result()))
                else:
                    assert self.bank == 1 and address == 0
                    self.instance.exports = self.exports
                    self.bank = 2
                    self.events.append("publish")
                item = next(self.calls, None)
                if item is None:
                    return 0
                self.events.append("invoke")
                self.bus = Bus(self.instance, *item)
                return 1
            assert bank == self.bank
            if self.fault and self.fault(bank, header, address):
                return 1
            space, size = header & 15, 1+((header >> 4) & 7)
            if header & 128:
                self.bus.write(space, address, size, value[0])
            else:
                value[0] = self.bus.read(space, address, size)
            return 0
        except BaseException as e:
            self.error = e
            return -1

    def run(self, seed=0xb007):
        lib = ct.CDLL(str(Path("build/guard/guard.so").resolve()))
        counts = (ct.c_uint64 * 6)()
        lib.drive.argtypes = [self.service_type, ct.POINTER(ct.c_uint64), ct.c_uint64,
                              ct.c_uint32]
        lib.drive.restype = ct.c_int
        result = lib.drive(self.service_type(self.serve), counts, 250_000_000, seed)
        if self.error:
            raise self.error
        self.counts = tuple(counts)
        return result


class Guard(unittest.TestCase):
    def test_sealed_start_and_repeated_calls(self):
        # Every read and write passes through the Verilog address firewall.
        g = Global(I32, 1, 21)
        seen = []
        def host(x):
            seen.append(x)
            return x * 2
        code = assemble('''(module
          (import "lib" "twice" (func $twice (param i32) (result i32)))
          (import "lib" "value" (global $g (mut i32)))
          (memory 1 2) (data (i32.const 1) "Q")
          (func $start global.get $g call $twice global.set $g)
          (start $start)
          (func (export "inc") (param i32) (result i32)
             global.get $g local.get 0 i32.add global.set $g global.get $g)
          (func (export "grow") (result i32) i32.const 1 memory.grow)
          (func (export "read") (result i32) i32.const 1 i32.load8_u)
          (func (export "trap") unreachable))''')
        calls = [("inc", [1]), ("trap", []), ("inc", [4]), ("grow", []), ("read", [])]
        env = {"lib": {"value": g, "twice": Function((b"\x7f", b"\x7f"), callback=host)}}
        r = Rack(code, calls, env)
        self.assertEqual(r.run(), 0)
        self.assertEqual(r.events, ["prepare", "start", "publish"] + ["invoke"] * 5)
        self.assertEqual(seen, [21])
        self.assertEqual(r.results, [(0, 43), (1, None), (0, 47), (0, 1), (0, 81)])
        self.assertEqual(g.value, 47)
        self.assertEqual(r.instance.memory.size, 2)
        self.assertTrue(all(n > 0 for n in r.counts))
        print("\nclocks, loader, start, guest, stalls, transactions", r.counts, flush=True)

    def test_no_start(self):
        code = assemble('(module (func (export "f") (result i32) i32.const 42))')
        r = Rack(code, [("f", [])])
        self.assertEqual(r.run(), 0)
        self.assertEqual(r.events, ["prepare", "publish", "invoke"])
        self.assertEqual(r.results, [(0, 42)])
        self.assertEqual(r.counts[2], 0)

    def test_rejected_boot_or_prepare(self):
        for r, result, events in [(Rack(b"bad"), 0x101, []),
                                  (Rack(assemble("(module)"), reject=True), 0x10a, ["prepare"]),
                                  (Rack(assemble("(module)"), fault=lambda *_: True), 0x10a, [])]:
            self.assertEqual(r.run(), result)
            self.assertEqual(r.events, events)
            self.assertIsNone(r.instance)

    def test_start_abort_and_faulted_write(self):
        code = assemble('''(module (import "e" "m" (memory 1))
          (data (i32.const 1) "A")
          (func $init i32.const 1 i64.const -1 i64.store unreachable)
          (start $init))''')
        for fault in (True, False):
            mem = Memory(1, None)
            r = Rack(code, imports={"e": {"m": mem}},
                     fault=lambda b, h, a: fault and b == 1 and h == 0xf4)
            self.assertEqual(r.run(), 0x10a if fault else 0x101)
            self.assertEqual(r.events, ["prepare", "start"])
            self.assertEqual(r.instance.exports, {})
            self.assertEqual(mem.data, {1: 65} if fault else {i: 255 for i in range(1, 9)})


if __name__ == "__main__":
    unittest.main()
