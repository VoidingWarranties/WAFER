# SPDX-License-Identifier: Apache-2.0
"""Exercise the alternate boot from stored bytes to physical transactions."""
from pathlib import Path
import unittest

from boot import (BootTimeout, Capacity, Invalid, Malformed, SegmentBounds,
                  StorageFault, Unlinked, catalogue, materialize)
from guard import Rack
from integration import assemble
from run import Simulator
from sable import Function, I32, Memory, Module
from treeboot import BUDGET, Port, Store, evaluator, journal, profile

HEADER = b"\0asm\1\0\0\0"


def add():
    return assemble(Path("formal/pilot/add.wat").read_text())


class TreeRack(Rack):
    """The real FPGA guard configured for the private storage service."""
    library = Path("build/tree-guard/guard.so")
    rejections = (Malformed, Invalid, Unlinked, SegmentBounds, Capacity, StorageFault)

    def __init__(self, *args, budget=BUDGET, **kwargs):
        self.budget = budget
        super().__init__(*args, **kwargs)

    def boot_port(self, code, catalog, count):
        self.store = Store(code, count, catalog, self.budget)
        return Port(evaluator(self.store), 1)

    def serve(self, bank, header, address, value):
        reply = super().serve(bank, header, address, value)
        if bank == 0 and reply < 0 and isinstance(self.error, (Capacity, StorageFault)):
            # Drive the last fault beat before re-raising on the host.
            self.stats = self.store.stats()
            return 1
        return reply

    def capture(self):
        # At this boundary stalls are all from the evaluator. Later
        # counts include the stalls in start and guest calls too.
        self.active_boot = self.clock[1] - self.clock[4]
        if self.boot.result() != 0:
            raise StorageFault("bad evaluator return")
        self.stats = self.store.stats()
        output = self.store.output()
        return journal(self.code, self.objects, self.catalog, output, self.checked_reports)

    def run(self, *args, **kwargs):
        with self.store:
            return super().run(*args, **kwargs)


class TreeProfile(unittest.TestCase):
    """The control-table walker is independent of the clocked tests."""
    def test_fixed_descriptors(self):
        with Store(b"", 0, b"") as device:
            actual = evaluator(device)
            expected = Module(actual.code, {"sable": {"store": actual.functions[0]}})
            self.assertEqual(expected.types, actual.types)
            self.assertEqual(expected.memory, actual.memory)
            self.assertEqual(expected.blocks, actual.blocks)
            self.assertEqual(expected.functions[1].entry, actual.functions[1].entry)
            self.assertEqual(expected.functions[1].locals, actual.functions[1].locals)
            self.assertEqual(expected.exports["prepare"], expected.functions[1])
            self.assertIsNone(expected.start)
            self.assertFalse(expected.globals)
            self.assertIsNone(expected.table)

    def test_empty_nonminimal_and_add(self):
        for code in [HEADER, HEADER + b"\x00\x81\x00\x00", add()]:
            result, stats = profile(code)
            checks = [0] * 7
            j = journal(code, (), b"", result, checks)
            self.assertEqual(checks[1], 1)
            self.assertEqual(j.start, 0xffffffff)
            if code == HEADER:
                self.assertEqual(result, [0, 0xffffffff])
                self.assertEqual(stats.moves, 492102)
            if code == add():
                self.assertEqual(stats.moves, 2030540)
                self.assertEqual((stats.nodes, stats.collections), (65536, 1))
                self.assertIn("add", materialize(j)[1])

    def test_reclamation(self):
        # Collect on a full arena as well as at multiples of 65536.
        # Relocation must preserve even a shared result, and cannot
        # affect the number of interactions with the evaluator.
        code = add()
        output, baseline = profile(code)
        for limit, collections in [(65536, 1), (56000, 1), (32768, 5), (25000, 25)]:
            with self.subTest(limit=limit):
                words, stats = profile(code, budget=limit)
                self.assertEqual(words, output)
                self.assertEqual((stats.nodes, stats.collections), (limit, collections))
                self.assertEqual((stats.moves, stats.depth), (baseline.moves, baseline.depth))

    def test_rejection(self):
        for code, reason, exc in [
            (b"", 1, Malformed),
            (HEADER + b"\0\1\1", 1, Malformed),
            (assemble("(module (func (result i32)))", "--no-check"), 2, Invalid),
            (assemble('(module (import "x" "y" (func)))'), 3, Unlinked),
            (assemble('(module (memory 0) (data (i32.const 0) "x"))'), 4, SegmentBounds),
        ]:
            out, stats = profile(code)
            self.assertEqual(out, [reason])
            self.assertGreater(stats.moves, 0)
            checks = [0] * 7
            with self.assertRaises(exc):
                journal(code, (), b"", out, checks)
            self.assertEqual(checks[1 + reason], 1)
        self.assertEqual(profile(HEADER, 1, b"")[0], [6])

    def test_host_and_segments(self):
        memory = Memory(1, 1)
        function = Function((bytes([I32]), bytes([I32])), callback=lambda x: x)
        catalog, objs = catalogue({"lib": {"memory": memory, "echo": function}})
        code = assemble("""(module
          (import "lib" "memory" (memory 1 1))
          (import "lib" "echo" (func $echo (param i32) (result i32)))
          (data (i32.const 65535) "Z")
          (func (export "x") (result i32) i32.const 1 call $echo))""")
        words, stats = profile(code, len(objs), catalog)
        self.assertFalse(memory.data)
        checks = [0] * 7
        image, exports = materialize(journal(code, objs, catalog, words, checks))
        self.assertEqual(checks[1], 1)
        self.assertIs(image.memory, memory)
        self.assertIs(image.functions[0], function)
        self.assertEqual(memory.data[65535], ord("Z"))
        self.assertIn("x", exports)
        self.assertGreater(stats.collections, 0)

    def test_stack_boundaries(self):
        with self.assertRaises(Capacity):
            profile(HEADER, budget=16)
        with self.assertRaises(BootTimeout):
            profile(HEADER, fuel=1)
        with Store(HEADER, 0, b"") as s:
            with self.assertRaises(StorageFault):
                s.move(12)
            with self.assertRaises(StorageFault):
                s.move(128)
        with self.assertRaises(StorageFault):
            s.move(1)
        with Store(HEADER, 0, b"") as s:
            for i in range(128):
                self.assertEqual(s.move(i + 128), 0)
            for i in reversed(range(128)):
                self.assertEqual(s.move(12), i)
            with self.assertRaises(StorageFault):
                s.output()

    def test_isolation(self):
        with Store(HEADER, 0, b"") as s:
            port = Port(evaluator(s), 1)
            for tx in [(4, 0, 1, 0), (5, 0, 8, 0), (2, 3, 8, 0), (10, 1, 8, 196610),
                       (10, 0, 8, 0)]:
                with self.assertRaises(StorageFault):
                    port.write(*tx)
            with self.assertRaises(StorageFault):
                port.read(10, 0, 8)
            port.write(2, 2, 8, 128)
            port.write(10, 0, 8, 196610)
            with self.assertRaises(StorageFault):
                port.write(10, 0, 8, 196610)
            self.assertEqual(port.read(10, 0, 8), 0)
            port.active = False
            with self.assertRaises(StorageFault):
                port.read(6, 1, 8)


class TreePins(unittest.TestCase):
    def test_unstalled_rejection(self):
        sim = Simulator(tree_boot=True, checked_boot=True)
        self.assertGreater(sim.limit, 704 * 2_030_540 + 243)
        self.assertEqual(Simulator(limit=5, tree_boot=True).limit, 5)
        self.assertEqual(Simulator().limit, 100_000_000)
        with self.assertRaises(Malformed):
            sim.instantiate(b"")
        self.assertEqual(sim.boot_cycles, 704 * sim.tree_stats.moves + 243)
        self.assertEqual(sim.checked_reports[2], 1)

    def test_guarded_rejection(self):
        rack = TreeRack(b"", checked=True)
        with self.assertRaises(Malformed):
            rack.run()
        self.assertEqual(rack.events, ["prepare"])
        self.assertIsNone(rack.instance)
        self.assertEqual(rack.checked_reports[2], 1)
        self.assertEqual(rack.status, 0x10a)
        self.assertGreater(rack.clock[4], 0)
        self.assertEqual(rack.clock[1] - rack.clock[4], 704 * rack.stats.moves + 242)

    def test_revocation(self):
        rack = TreeRack(add())
        self.assertEqual(rack.run(limit=2000), -11)
        self.assertIsNone(rack.instance)
        self.assertFalse(rack.events)
        with self.assertRaises(ValueError):
            rack.run()

    def test_fault(self):
        rack = TreeRack(HEADER, fault=lambda bank, header, address: header == 0xfa)
        self.assertEqual(rack.run(), 0x10a)
        self.assertIsNone(rack.instance)
        self.assertFalse(rack.events)

    def test_capacity(self):
        # Keep all 256 byte values live through the first collection.
        code = bytes(range(256))
        with Store(code, 0, b"") as s:
            bound = s.stats().nodes
        rack = TreeRack(code, budget=bound)
        with self.assertRaises(Capacity):
            rack.run()
        self.assertEqual(rack.status, 0x10a)
        self.assertEqual(rack.stats.moves, 402)
        self.assertEqual(rack.stats.nodes, bound)
        self.assertIsNone(rack.instance)
        self.assertFalse(rack.events)
        self.assertFalse(rack.boot.active)


class TreeLong(unittest.TestCase):
    def test_publication(self):
        rack = TreeRack(add(), [("add", ()), ("add", ())], checked=True)
        self.assertEqual(rack.run(limit=2_000_000_000), 0)
        self.assertEqual(rack.results, [(0, 42), (0, 42)])
        self.assertEqual(rack.events, ["prepare", "publish", "invoke", "invoke"])
        self.assertEqual(rack.checked_reports[1], 1)
        self.assertEqual(rack.stats.moves, 2030540)
        self.assertEqual(rack.active_boot, 704 * rack.stats.moves + 242)
        self.assertEqual((rack.stats.nodes, rack.stats.collections), (65536, 1))
        print(rack.counts, rack.stats)


if __name__ == "__main__":
    unittest.main()
