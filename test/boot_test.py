# SPDX-License-Identifier: Apache-2.0
"""Exercise boot, rejection and handoff through the actual byte pins."""
from dataclasses import replace
from pathlib import Path
import unittest
from unittest.mock import patch

from boot import (BootBus, BootTimeout, Capacity, Controller, Invalid, Journal, Malformed, PORTS,
                  RECORD, SegmentBounds, StartTrap, StorageFault, Unlinked,
                  catalogue, finish, materialize, run_loader, StackLimit, Disagreement)
from integration import assemble
from run import Simulator
from wafer import (Function, Global, I32, I64, Memory, Module, Table, Trap, MASK)

HEAD = b"\0asm\1\0\0\0"


class Boot(unittest.TestCase):
    def setUp(self):
        self.sim = Simulator(seed=0x5ab1e, boot=True)
        self.boot = self.sim.instantiate

    def test_no_verdict_on_interrupted_boot(self):
        with self.assertRaises(ValueError):
            Simulator(limit=-1)
        self.sim.limit = 238
        with patch("boot.confirm", side_effect=AssertionError("premature receipt")):
            with self.assertRaises(BootTimeout):
                self.boot(HEAD)
            for status, error in ((9, StackLimit), (4, Disagreement), (10, StorageFault)):
                with patch.object(self.sim, "_drive", side_effect=Trap(status)):
                    with self.assertRaises(error):
                        self.boot(HEAD)
                self.assertEqual(self.sim.controller.phase, "abort")
        self.assertEqual(sum(self.sim.checked_reports), 0)
        self.sim.limit = 1_000_000
        self.assertEqual(self.boot(HEAD).exports, {})

    def test_no_host_decoder_or_ambient_mailbox(self):
        code = assemble('''(module
          (func (export "answer") (result i32) i32.const 40 i32.const 2 i32.add))''')
        with patch.object(Module, "__init__", side_effect=AssertionError("host loader")), \
             patch("subprocess.run", side_effect=AssertionError("tool")):
            m = self.boot(code)
            self.assertGreater(self.sim.boot_cycles, 10000)
            self.assertEqual(self.sim.executed, set())
            self.assertEqual(self.sim.invoke(m, "answer"), 42)
            self.assertEqual(m.code, code)
            self.assertEqual(self.sim.controller.phase, "invoke")
            with self.assertRaises(StorageFault):
                self.sim.controller.instantiate(code)
        with self.assertRaises(Unlinked):
            self.boot(assemble('(module (import "wafer.boot" "prepare" (func)))'))

    def test_snapshot_and_atomicity(self):
        source = bytearray(assemble('''(module
          (import "a" "notify" (func $notify))
          (func $on_start call $notify) (start $on_start)
          (func (export "answer") (result i32) i32.const 99))'''))
        original = bytes(source)
        seen = []
        def mutate():
            source[:] = b"bad!"
            seen.append(self.sim.controller.phase)
        env = {"a": {"notify": Function((b"", b""), callback=mutate)}}
        m = self.boot(source, env)
        self.assertEqual(m.code, original)
        self.assertEqual([self.sim.invoke(m, "answer") for _ in range(2)], [99, 99])
        self.assertEqual(seen, ["start"])

    def test_shared_identity_and_cross_instance(self):
        a = self.boot(assemble('''(module
          (table (export "t") 2 3 funcref)
          (memory (export "m") 1 2)
          (global (export "g") (mut i32) (i32.const 3))
          (func (export "inc") (param i32) (result i32)
              global.get 0 local.get 0 i32.add global.set 0 global.get 0)
          (elem (i32.const 1) 0))'''))
        b = self.boot(assemble('''(module
          (type $f (func (param i32) (result i32)))
          (type $alias (func (param i32) (result i32)))
          (import "a" "t" (table 1 4 funcref))
          (import "a" "m" (memory 1 2))
          (import "a" "g" (global (mut i32)))
          (import "a" "inc" (func $inc (type $f)))
          (import "a" "inc" (func $again (type $alias)))
          (export "same" (func $again))
          (data (i32.const 2) "xy")
          (func (export "go") (result i32)
             i32.const 4 call $inc i32.const 1 call_indirect (type $alias)))'''),
                      {"a": a.exports})
        self.assertIs(a.table, b.table)
        self.assertIs(a.memory, b.memory)
        self.assertIs(a.globals[0], b.globals[0])
        self.assertIs(a.functions[0], b.exports["same"])
        self.assertEqual(a.memory.data, {2: 120, 3: 121})
        self.assertEqual(self.sim.invoke(b, "go"), 14)
        self.assertEqual(a.globals[0].value, 14)
        self.assertEqual(self.sim.invoke(a, "inc", [1]), 15)
        self.assertEqual(b.type_id(b.types[0]), b.type_id(b.types[1]))

    def test_mutable_aliases(self):
        code = assemble(Path("examples/aliases.wat").read_text())
        g, h = Global(I32, 1, 40), Global(I32, 1, 40)
        m = self.boot(code, {"env": {"g": g, "h": h}})
        self.assertIs(m.exports["left"], g)
        self.assertIs(m.exports["right"], g)
        self.assertIs(m.exports["other"], h)
        self.assertEqual(g.value, 41)
        self.assertEqual(self.sim.invoke(m, "next"), 42)
        with self.assertRaises(Trap) as fault:
            self.sim.invoke(m, "stop", [255])
        self.assertEqual(fault.exception.code, 1)
        self.assertEqual(self.sim.invoke(m, "read"), 255)
        self.assertEqual((g.value, h.value), (255, 40))

    def test_imported_initializer_and_last_byte(self):
        memory = Memory(65536, 65536)
        env = {"": {"addr": Global(I32, 0, MASK), "mem": memory}}
        m = self.boot(assemble('''(module
          (import "" "addr" (global $a i32))
          (import "" "mem" (memory 1))
          (global (export "copy") i32 (global.get $a))
          (data (global.get $a) "!")
          (func (export "read") (result i32) global.get $a i32.load8_u))'''), env)
        self.assertEqual(m.exports["copy"].value, MASK)
        self.assertEqual(memory.data, {MASK: 33})
        self.assertEqual(self.sim.invoke(m, "read"), 33)

    def test_late_segment_failure_rolls_back(self):
        mem, tab = Memory(1, 1, {0: 17}), Table(2, 2)
        env = {"a": {"m": mem, "t": tab}}
        with self.assertRaises(SegmentBounds):
            self.boot(assemble('''(module
              (import "a" "m" (memory 1)) (import "a" "t" (table 2 funcref))
              (func) (elem (i32.const 0) 0)
              (data (i32.const 0) "mutated")
              (data (i32.const 65535) "bad"))'''), env)
        self.assertEqual(mem.data, {0: 17})
        self.assertEqual(tab.elements, {})
        self.assertEqual(self.sim.controller.phase, "abort")

    def test_start_trap_keeps_effects_without_publication(self):
        mem, tab = Memory(1, None), Table(2, None)
        env = {"a": {"m": mem, "t": tab}}
        with self.assertRaises(StartTrap) as ctx:
            self.boot(assemble('''(module
              (import "a" "m" (memory 1)) (import "a" "t" (table 2 funcref))
              (func (export "escaped") (result i32) i32.const 42)
              (elem (i32.const 0) 0) (data (i32.const 0) "ok")
              (func $init i32.const 1 i32.const 123 i32.store8 unreachable)
              (start $init))'''), env)
        self.assertEqual(ctx.exception.code, 1)
        self.assertEqual(self.sim.controller.phase, "abort")
        self.assertEqual(mem.data, {0: 111, 1: 123})
        self.assertEqual(tab.elements[0].owner.exports, {})
        with self.assertRaises(StorageFault):
            self.sim.controller.instantiate(HEAD)

    def test_link_failures(self):
        env = {"s": {"f": Function((bytes([I64]), b"")),
                     "mem": Memory(1, None), "g": Global(I32, 0, 0)}}
        for field, desc in [("f", "func (param i32)"), ("mem", "memory 1 2"),
                            ("g", "global (mut i32)"), ("missing", "func")]:
            with self.subTest(desc=desc), self.assertRaises(Unlinked):
                self.boot(assemble(f'(module (import "s" "{field}" ({desc})))'), env)

    def test_padded_encoding_matches_reference_descriptors(self):
        padded = HEAD + bytes.fromhex(
            "01 8580808000" +
            " 01 60 00 01 7f 03 02 01 00 07 05 01 01 66 00 00"
            " 0a 0d 01 0b 00 02 7f 41 aa 80 80 80 00 0b 0b")
        ref, m = Module(padded), self.boot(padded)
        self.assertEqual(self.sim.invoke(m, "f"), 42)
        self.assertEqual(m.blocks, ref.blocks)
        self.assertEqual(m.types, ref.types)
        self.assertEqual(m.functions[0].entry, ref.functions[0].entry)

    def test_error_stages(self):
        invalid = assemble('(module (func i64.const 0 i32.eqz drop))', '--no-check')
        for b in [HEAD[:-1], HEAD+b'\x00\x02\x01\x80',
                  HEAD+b'\0\x04\x03\xed\xa0\x80',
                  HEAD+bytes.fromhex('018080808010'), invalid+b'\x0c\0',
                  HEAD+bytes.fromhex('010100010100')]:
            with self.subTest(code=b.hex()), self.assertRaises(Malformed):
                self.boot(b)
        with self.assertRaises(Invalid):
            self.boot(invalid)
        with self.assertRaises(Invalid):
            self.boot(assemble('(module (import "" "f" (func)) (func i32.add))', '--no-check'))
        with self.assertRaises(Capacity):
            self.boot(HEAD + bytes(PORTS["candidate"]))
        with self.assertRaises(Capacity):
            self.boot(assemble('(module (func (local ' + "i32 "*32768 + ')))'))

    def test_store_isolation_and_tampering(self):
        bus = BootBus(HEAD, b"ABCD", 0)
        for p in ("candidate", "catalog"):
            first = bus.ports[p]
            for addr in (first-1, first, first+PORTS[p]-1):
                with self.assertRaises(StorageFault):
                    bus.write(4, addr, 2, 0)
        with self.assertRaises(StorageFault):
            bus.write(10, 0, 8, 0)
        with self.assertRaises(StorageFault):
            bus.copy_out("report", 4)
        bus.active = False
        with self.assertRaises(StorageFault):
            bus.read(1, 0, 1)
        with self.assertRaises(StorageFault):
            finish(HEAD, (), 0, bytes(20), lambda n: b"")
        m = Memory(1, None)
        events = [RECORD.pack(4, 1, 0, 0, 0, 0), RECORD.pack(8, 0, 0, 4, 0, 0),
                  RECORD.pack(8, 65536, 0, 4, 0, 0)]
        with self.assertRaises(StorageFault):
            materialize(Journal(HEAD, (m,), MASK, b''.join(events)))
        self.assertEqual(m.data, {})
        def substitute(*args):
            return replace(run_loader(*args), code=HEAD + b"\0")
        with self.assertRaises(StorageFault):
            Controller(self.sim, substitute).instantiate(HEAD)

    def test_storage_fault_discards_incomplete_generation(self):
        seen = []
        def fail(bus, *, loader):
            seen.append(bus)
            raise Trap(10)
        with patch.object(self.sim, "_drive", side_effect=fail), self.assertRaises(StorageFault):
            self.boot(HEAD)
        self.assertEqual(self.sim.controller.phase, "abort")
        self.assertFalse(seen[0].active)
        with self.assertRaises(StorageFault):
            catalogue({"": {"invalid": Global(I32, 0, -1)}})


if __name__ == "__main__":
    unittest.main()
