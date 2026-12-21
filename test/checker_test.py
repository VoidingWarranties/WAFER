# SPDX-License-Identifier: Apache-2.0
"""Differential and mutation checks on the pin-level receipt path."""
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import boot
import boot_test
from integration import assemble
from run import Simulator
from wafer import Global, Memory, I32, I64, F32, F64


class Checked(boot_test.Boot):
    def setUp(self):
        self.sim = Simulator(seed=0x5ab1e, checked_boot=True)
        self.boot = self.sim.instantiate

    def test_no_host_decoder_or_ambient_mailbox(self):
        # An independent host checker is required in this mode.
        with patch.object(boot, "CHECKER", Path("build/absent-checker")):
            with self.assertRaises(boot.StorageFault):
                self.boot(boot_test.HEAD)
        self.assertEqual(self.sim.controller.phase, "abort")
        self.boot(boot_test.HEAD)
        self.assertEqual(self.sim.checked_reports[1], 1)

    def test_complete_capture(self):
        source = assemble('''(module
          (type $a (func (result i32)))
          (import "π" "m" (memory 1 3))
          (import "π" "g" (global i32))
          (table 2 funcref)
          (elem (i32.const 1) 0)
          (func (export "x") (type $a) (local i32)
            block (result i32)
              global.get 0 if (result i32) i32.const 10 else i32.const 20 end
            end)
          (func $start) (start $start)
          (data (i32.const 12) "a")
          (data (i32.const 12) "b"))''')
        mem = Memory(1, 2)
        env = {"π": {"m": mem, "g": Global(I32, 0, 2)}}
        with patch.object(boot, "confirm", wraps=boot.confirm) as verify:
            m = self.boot(source, env)
        self.assertEqual(self.sim.invoke(m, "x"), 10)
        self.assertEqual(mem.data[12], ord("b"))
        code, count, catalog, result, report, rows = verify.call_args.args
        self.assertGreater(result, 10)
        self.assertEqual(boot.confirm(code, count, catalog, result, report, rows), 1)
        for idx, buf in ((4, report), (5, rows)):
            for off in range(0, len(buf), 4):
                args = list(verify.call_args.args)
                args[idx] = buf[:off]+bytes([buf[off] ^ 1])+buf[off+1:]
                with self.subTest(buffer=idx, offset=off), self.assertRaises(boot.StorageFault):
                    boot.confirm(*args)
        for idx, wrong in ((0, code[:-1]), (1, count-1), (2, catalog[:-1]),
                           (3, result+1), (3, None), (5, rows+bytes(24)), (5, rows[:-1])):
            args = list(verify.call_args.args)
            args[idx] = wrong
            with self.subTest(substitution=idx), self.assertRaises(boot.StorageFault):
                boot.confirm(*args)

    def test_no_effect_on_disagreement(self):
        src = assemble('(module (import "a" "m" (memory 1)) (data (i32.const 0) "x"))')
        mem = Memory(1, 1, {0: 45})
        original = boot.BootBus.copy_out

        def corrupt(bus, region, size):
            data = original(bus, region, size)
            if region == "journal":
                # In-bounds address but different from the declared destination.
                i = boot.RECORD.size + 4
                return data[:i]+bytes([1])+data[i+1:]
            return data
        with patch.object(boot.BootBus, "copy_out", corrupt), \
             patch.object(boot, "materialize", side_effect=AssertionError("early commit")):
            with self.assertRaisesRegex(boot.StorageFault, "disagree"):
                self.boot(src, {"a": {"m": mem}})
        self.assertEqual(self.sim.controller.phase, "abort")
        self.assertEqual(mem.data, {0: 45})

    def test_rejection_must_match(self):
        with patch.object(boot, "confirm", wraps=boot.confirm) as verify:
            with self.assertRaises(boot.Malformed):
                self.boot(b"bad")
        code, n, cat, ret, report, rows = verify.call_args.args
        self.assertIsNone(ret)
        self.assertEqual(boot.confirm(code, n, cat, ret, report, rows), 2)
        for reason in (0, 2, 3, 4, 5, 6):
            with self.subTest(reason=reason), self.assertRaises(boot.StorageFault):
                boot.confirm(code, n, cat, ret, bytes([reason])+report[1:], rows)
        with self.assertRaises(boot.StorageFault):
            boot.confirm(boot_test.HEAD, n, cat, ret, report, rows)

    def test_bit_patterns(self):
        env = {"": {"a": Global(I64, 0, 2**64-1), "b": Global(F32, 0, 0xff800001),
                    "c": Global(F64, 0, 0xfff0000000000012)}}
        m = self.boot(assemble('''(module
            (import "" "a" (global i64)) (import "" "b" (global f32))
            (import "" "c" (global f64))
            (global (export "x") i64 (global.get 0))
            (global (export "y") f32 (global.get 1))
            (global (export "z") f64 (global.get 2)))'''), env)
        for a, b in zip("xyz", "abc"):
            self.assertEqual(m.exports[a].value, env[""][b].value)

    def test_truncated_or_extra_transport(self):
        for msg in (b"", bytes(28), bytes(49), b"\xff"*28):
            p = subprocess.run([boot.CHECKER], input=msg, capture_output=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertEqual(p.stdout, b"")


if __name__ == "__main__":
    unittest.main()
