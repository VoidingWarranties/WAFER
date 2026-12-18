# SPDX-License-Identifier: Apache-2.0
"""Boundary conditions and integration tests beyond the WG core scripts."""
import ctypes as ct
from pathlib import Path
import subprocess
import tempfile
import unittest

from image import pack
from run import Simulator, library
from sable import Function, Global, I32, Module, Trap, ValidationError
import sable_board
import sable_image


def assemble(wat, *flags):
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / "program.wasm"
        subprocess.run(["wat2wasm", *flags, "-", "-o", str(dest)],
                       input=wat.encode(), check=True)
        return dest.read_bytes()


class Port:
    value = 0


class Board:
    """Subset of ttboard's API connected to the synthesized design's RTL pins."""
    def __init__(self):
        self.ui_in, self.uio_in, self.uio_oe_pico = Port(), Port(), Port()
        self.uo_out, self.uio_out = Port(), Port()
        self.lib = library()
        self.lib.new_project.restype = ct.c_void_p
        self.lib.step_project.argtypes = [ct.c_void_p] + [ct.c_int]*3
        self.lib.free_project.argtypes = [ct.c_void_p]
        self.top = self.lib.new_project()

    def clock_project_stop(self):
        pass

    def reset_project(self, put_in_reset):
        self.reset = put_in_reset

    def clock_project_once(self):
        assert self.uio_oe_pico.value == 3
        out = self.lib.step_project(self.top, self.reset, self.ui_in.value, self.uio_in.value)
        self.uo_out.value = out & 255
        self.uio_out.value = out >> 8

    def close(self):
        self.lib.free_project(self.top)


class Integration(unittest.TestCase):
    def setUp(self):
        self.sim = Simulator(seed=0xabc)

    def test_board(self):
        board = Board()
        self.addCleanup(board.close)
        self.assertEqual(sable_board.run(board, sable_image.IMAGE), 120)
        self.assertEqual(board.uio_oe_pico.value, 0)
        m = Module(assemble('''(module
          (memory 0 1) (table 1 funcref)
          (type $t (func (result i32)))
          (func $read (type $t) i32.const 3 i32.load)
          (elem (i32.const 0) $read)
          (func $init i32.const 1 memory.grow drop
            i32.const 3 i32.const 255 i32.store)
          (start $init)
          (func (export "read") (param i32) (result i32)
            local.get 0 call_indirect (type $t)))'''))
        self.assertEqual(sable_board.run(board, pack(m, "read", [0])), 255)
        with self.assertRaisesRegex(RuntimeError, "trap 6"):
            sable_board.run(board, pack(m, "read", [1]))

    def test_last_byte_and_grow(self):
        m = Module(assemble('''(module (memory 0 65536)
          (func (export "grow") (param i32) (result i32) local.get 0 memory.grow)
          (func (export "size") (result i32) memory.size)
          (func (export "write") (param i32)
            local.get 0 i64.const 0x1122334455667788 i64.store)
          (func (export "high") (result i32)
            i32.const 0 i32.load8_u offset=4294967295)
          (func (export "wrap") (result i32)
            i32.const 1 i32.load8_u offset=4294967295))'''))
        call = lambda name, *args: self.sim.invoke(m, name, args)
        self.assertEqual(call("grow", 65536), 0)
        self.assertEqual(call("grow", 0xffffffff), 0xffffffff)
        self.assertEqual(call("size"), 65536)
        self.assertEqual(call("high"), 0)
        call("write", -8)
        before = m.memory.data.copy()
        self.assertEqual(call("high"), 0x11)
        for args in [("write", -7), ("wrap",)]:
            with self.assertRaises(Trap) as t:
                call(*args)
            self.assertEqual(t.exception.code, 5)
            self.assertEqual(m.memory.data, before)

    def test_imports(self):
        sig = (bytes([I32, I32]), bytes([I32]))
        imports = {"env": {
            "sub": Function(sig, callback=lambda a, b: a-b),
            "g": Global(I32, 1, 3)}}
        m = self.sim.instantiate(assemble('''(module
          (import "env" "sub" (func $sub (param i32 i32) (result i32)))
          (import "env" "g" (global $g (mut i32)))
          (func $init i32.const 8 global.set $g)
          (start $init)
          (export "sub" (func $sub))
          (func (export "calc") (param i32) (result i32)
            i32.const 17 global.get $g local.get 0 call $sub i32.add))'''), imports)
        self.assertEqual(self.sim.invoke(m, "sub", [4, 5]), 0xffffffff)
        self.assertEqual(self.sim.invoke(m, "calc", [6]), 19)
        self.assertEqual(imports["env"]["g"].value, 8)

    def test_table_growth_by_host(self):
        # A host is allowed to grow a table in Wasm 1.0, even though the
        # instruction set has no table.grow opcode. Observe the installed
        # function and the extra page during the very same invocation.
        def grow():
            m.table.size = 1
            m.table.elements[0] = m.exports["value"]
            m.memory.size = 1

        imports = {"env": {"grow": Function((b"", b""), callback=grow)}}
        m = self.sim.instantiate(assemble('''(module
          (type $t (func (result i32)))
          (import "env" "grow" (func $grow))
          (table (export "table") 0 1 funcref)
          (memory (export "memory") 0 1)
          (func (export "value") (type $t) i32.const 41)
          (func (export "run") (result i32)
            call $grow i32.const 0 call_indirect (type $t)
            memory.size i32.add))'''), imports)
        self.assertEqual(self.sim.invoke(m, "run"), 42)

    def test_oversized_memory_report(self):
        # Inject corrupt boot metadata after validation. Wasm32's address
        # ceiling still applies even if the host advertises more pages.
        m = Module(assemble('''(module (memory 1)
          (func (export "more") (result i32) i32.const 1 memory.grow)
          (func (export "past") i32.const -1 i64.const 3 i64.store))'''))
        m.memory.maximum = 84569
        m.memory.size = 65536
        self.assertEqual(self.sim.invoke(m, "more"), 0xffffffff)
        self.assertEqual(m.memory.size, 65536)
        m.memory.size = m.memory.maximum
        with self.assertRaises(Trap) as t:
            self.sim.invoke(m, "past")
        self.assertEqual(t.exception.code, 5)
        self.assertFalse(m.memory.data)

    def test_leb_boundaries(self):
        # Exercise ten, five and nine LEB groups respectively.
        m = Module(assemble('''(module
          (func (export "min") (result i64) i64.const -9223372036854775808)
          (func (export "max") (result i32) i32.const 2147483647)
          (func (export "pad") (result i64) i64.const 72057594037927936))'''))
        self.assertEqual(self.sim.invoke(m, "min"), 1 << 63)
        self.assertEqual(self.sim.invoke(m, "max"), (1 << 31)-1)
        self.assertEqual(self.sim.invoke(m, "pad"), 1 << 56)

    def test_long_branch_table(self):
        # Both the vector length and the depth of the outer label require
        # multibyte LEBs. Each choice skips a different number of entries.
        targets = " ".join("$outer" if i == 130 else "$inner" for i in range(132))
        source = f"""(module
          (func (export "choose") (param i32) (result i32)
            block $outer (result i32)
              {"block (result i32) " * 128}
                block $inner (result i32)
                  i32.const 39 local.get 0 br_table {targets} $outer
                end
                i32.const 3 i32.add
              {"end " * 128}
            end))"""
        m = Module(assemble(source))
        for i in (0, 127, 128, 129, 130, 131, 132, 0xffffffff):
            with self.subTest(index=i):
                answer = self.sim.invoke(m, "choose", [i])
                self.assertEqual(answer, 39 if i == 130 or i >= 132 else 42)

    def test_reserved_bytes_at_pins(self):
        # Negative hardware test. Corrupt the opcode *after* validation so
        # that the silicon decoder, not the host validator, sees each byte.
        m = Module(assemble('(module (func (export "bad") unreachable ' + 'nop '*10 + '))'))
        pc = m.exports["bad"].entry
        original = m.code
        reserved = [*range(6, 11), *range(18, 26), *range(28, 32),
                    *range(37, 40), *range(192, 256)]
        self.assertEqual(len(reserved), 256 - 172)
        malformed = [bytes([b]) for b in reserved]
        malformed += [bytes.fromhex(s) for s in (
            "11 00 01", "3f 01", "40 01", "02 00", "03 70", "04 7b")]
        malformed.extend([b"\x41" + b"\x80"*5, b"\x42" + b"\x80"*10])
        for raw in malformed:
            with self.subTest(encoding=raw.hex()):
                m.code = original[:pc] + raw + original[pc+len(raw):]
                with self.assertRaises(Trap) as t:
                    self.sim.invoke(m, "bad")
                self.assertEqual(t.exception.code, 8)

    def test_no_extensions(self):
        for module in [
            "(func i32.const 0 i32.extend8_s drop)",
            "(func f32.const 0 i32.trunc_sat_f32_s drop)",
            "(func (result i32 i64) i32.const 1 i64.const 2)",
            "(memory 1) (func i32.const 0 i32.const 0 i32.const 1 memory.copy)",
            "(func (param v128))",
            "(func ref.null func drop)",
            "(func (result i32) i32.const 1 i32.const 2 i32.const 0 select (result i32))",
            "(memory i64 1)",
            "(memory 1 1 shared)",
            "(memory 1) (memory 2)",
            "(memory 1) (data \"passive\")",
            "(table 1 funcref) (table 2 funcref)",
            "(func $f) (func return_call $f)",
            "(global i32 i32.const 1 i32.const 2 i32.add)",
            "(tag (param i32))",
            "(func v128.const i32x4 0 1 2 3 drop)",
        ]:
            with self.subTest(module=module):
                binary = assemble(f"(module {module})", "--enable-all")
                with self.assertRaises(ValidationError):
                    Module(binary)


if __name__ == "__main__":
    unittest.main()
