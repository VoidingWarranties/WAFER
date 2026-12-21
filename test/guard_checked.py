# SPDX-License-Identifier: Apache-2.0
"""Read the journal through the backing store of the combined circuits."""
import unittest
from unittest.mock import patch

from boot import BootBus, Capacity, Disagreement, Invalid, Malformed, SegmentBounds, Unlinked
from guard import Rack
from integration import assemble
from wafer import Memory


HEADER = b"\0asm\1\0\0\0"


class CheckedGuard(unittest.TestCase):
    def test_stateful_trace(self):
        code = assemble("""(module
            (global $g (mut i32) (i32.const 40))
            (func $inc global.get $g i32.const 1 i32.add global.set $g)
            (start $inc)
            (func (export "next") (result i32) call $inc global.get $g))""")
        r = Rack(code, [("next", []), ("next", [])], checked=True)
        self.assertEqual(r.run(seed=0), 0)
        self.assertEqual(r.checked_reports, [0, 1, 0, 0, 0, 0, 0])
        self.assertEqual(r.events, ["prepare", "start", "publish", "invoke", "invoke"])
        self.assertEqual(r.results, [(0, 42), (0, 43)])
        # BenchCounter.complete includes the final sample of each invocation.
        self.assertEqual(r.counts[1:5], (834133, 341, 2*537, 0))

    def test_timeout_before_last_sample(self):
        # Includes four initial quiet clocks, seal and two reset gaps.
        r = Rack(HEADER, checked=True)
        self.assertEqual(r.run(seed=0, limit=7+62297-1), -11)
        self.assertIsNone(r.instance)
        self.assertEqual(sum(r.checked_reports), 0)
        r = Rack(HEADER, checked=True)
        self.assertEqual(r.run(seed=0, limit=7+62297+2), 0)
        self.assertEqual(r.counts[1], 62297)
        self.assertEqual(r.checked_reports[1], 1)

    def test_all_rejection_reasons(self):
        for error, src, decision in (
            (Malformed, b"", 2),
            (Invalid, HEADER + bytes([5, 4, 1, 1, 2, 1]), 3),
            (Unlinked, assemble('(module (import "a" "b" (func)))'), 4),
            (SegmentBounds, assemble('(module (memory 0) (data (i32.const 0) "!"))'), 5),
            (Capacity, HEADER + bytes.fromhex("010401600000030201000a080106018080027f0b"), 6),
        ):
            r = Rack(src, checked=True)
            with self.subTest(decision=decision):
                with self.assertRaises(error):
                    r.run()
                self.assertEqual(r.status, 0x101)
                self.assertEqual(r.checked_reports[decision], 1)
                self.assertEqual(r.events, [])
                self.assertIsNone(r.instance)

    def test_mutation_denies_on_physical_guard(self):
        src = assemble('(module (import "" "m" (memory 1)) (data (i32.const 1) "A"))')
        mem = Memory(1, 1, {1: 66})
        original = BootBus.copy_out

        def corrupt(bus, region, size):
            data = original(bus, region, size)
            if region == "journal":
                return data[:-1]+bytes([data[-1] ^ 1])
            return data

        r = Rack(src, imports={"": {"m": mem}}, checked=True)
        with patch.object(BootBus, "copy_out", corrupt), self.assertRaises(Disagreement):
            r.run()
        self.assertEqual(r.status, 0x10a)
        self.assertEqual(r.events, ["prepare"])
        self.assertIsNone(r.instance)
        self.assertEqual(mem.data, {1: 66})


if __name__ == "__main__":
    unittest.main()
