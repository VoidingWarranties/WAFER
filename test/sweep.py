# SPDX-License-Identifier: Apache-2.0
"""Generate a repeatable pin trace exercising every Wasm 1.0 opcode."""
import argparse
import random
from pathlib import Path

from integration import Board, assemble
from sable import Module
from image import pack
from sable_board import Target
from sable_check import check


def program():
    # Give each opcode well-typed operands. All arithmetic stays in range
    # for trapping operations. Every intermediate stack write crosses the bus.
    lines = ['''(module
      (type $t (func (result i32)))
      (table 1 funcref) (memory 1 2)
      (global $g (mut i32) (i32.const 0))
      (func $f (type $t) i32.const 42 return)
      (elem (i32.const 0) $f)
      (func (export "all") (result i32) (local i32)
        nop i32.const 4 local.set 0 local.get 0 local.tee 0 global.set $g
        global.get $g if nop else unreachable end
        block loop i32.const 0 br_if 0 br 1 end end
        block i32.const 2 br_table 0 0 0 end
        call $f i32.const 0 call_indirect (type $t) i32.const 1 select drop
        memory.size drop i32.const 1 memory.grow drop
    ''']

    def ops(t, names, arity=1):
        for name in names.split():
            lines.append(f"{t}.const 9 " + (f"{t}.const 2 " if arity == 2 else "")
                         + f"{t}.{name} drop")

    for t in ["i32", "i64"]:
        ops(t, "eqz clz ctz popcnt")
        ops(t, "eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u "
               "add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u rotl rotr", 2)
        for f in ["f32", "f64"]:
            for suffix in ["s", "u"]:
                lines += [f"{f}.const 5.75 {t}.trunc_{f}_{suffix} drop",
                          f"{t}.const -3 {f}.convert_{t}_{suffix} drop"]
    for t in ["f32", "f64"]:
        ops(t, "abs neg ceil floor trunc nearest sqrt")
        ops(t, "eq ne lt gt le ge add sub mul div min max copysign", 2)
    lines += ["i64.const -1 i32.wrap_i64 i64.extend_i32_s drop",
              "i32.const -1 i64.extend_i32_u drop",
              "f32.const 3.25 f64.promote_f32 f32.demote_f64 drop",
              "f64.const -1 i64.reinterpret_f64 f64.reinterpret_i64 drop",
              "f32.const -1 i32.reinterpret_f32 f32.reinterpret_i32 drop"]
    for t in ["i32", "i64", "f32", "f64"]:
        widths = [""] + (["8", "16"] if t[0] == "i" else []) + (["32"] if t == "i64" else [])
        for w in widths:
            lines.append(f"i32.const 3 {t}.const -1 {t}.store{w} offset=2 align=1")
            for ext in ["_s", "_u"] if w else [""]:
                lines.append(f"i32.const 3 {t}.load{w}{ext} offset=2 align=1 drop")
    lines.append('''i32.const 42)
        (func (export "trap") unreachable))''')
    return "\n".join(lines)


def trace():
    module = Module(assemble(program()))
    executed = set()
    board = Board()
    rng = random.Random(123)
    try:
        for entry in ["all", "trap"]:
            code, records, memory, _, _, _ = pack(module, entry, [])
            target = Target(code, records, memory)
            board.uio_oe_pico.value = 3
            for i in range(100000):
                reset = i < 4
                flags, tx = board.uio_out.value, board.uo_out.value
                ready = int(not reset and rng.randrange(5) != 0)
                rx = rng.randrange(256)
                if ready and flags & 4:
                    if flags & 128:
                        # Tracker sees the address one beat at a time.
                        fetching = True
                    elif flags & 8:
                        fetching = False
                    rx = target.respond(flags, tx)
                    if flags & 16 and fetching:
                        executed.add(rx)
                board.reset_project(reset)
                board.ui_in.value = rx
                board.uio_in.value = ready
                board.clock_project_once()
                yield int(reset), ready, rx, board.uio_out.value, board.uo_out.value
                if board.uio_out.value & 32:
                    assert board.uo_out.value == (entry == "trap")
                    if entry == "all":
                        assert records[2, 0] == 42
                    break
            else:
                raise RuntimeError("timeout")
        assert len(executed) == 172, sorted(executed)
    finally:
        board.close()


def test_board(path):
    board = Board()
    try:
        assert check(board, str(path)) == 31233
        assert board.uio_oe_pico.value == 0
        # Corrupt only an expected output. The test must stop at that
        # exact edge, and release the bus even in the error path.
        damaged = bytearray(path.read_bytes())
        damaged[3*99+2] ^= 1
        bad = Path("build/fault.bin")
        bad.write_bytes(damaged)
        try:
            check(board, str(bad))
        except RuntimeError as err:
            assert str(err).startswith("clock 100 expected "), err
        else:
            raise AssertionError("undetected pin error")
        assert board.uio_oe_pico.value == 0
        print("PASS board pin check and injected mismatch at clock 100")
    finally:
        board.close()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--update-board", action="store_true", help="regenerate board/sable.bin")
    args = p.parse_args()
    packed = bytearray()
    with Path("build/pins.txt").open("w") as f:
        for n, row in enumerate(trace(), 1):
            f.write("%x %x %02x %02x %02x\n" % row)
            reset, ready, rx, flags, tx = row
            assert not (flags & 3)
            packed.extend((flags | (reset << 1) | ready, rx, tx))
    print(f"Trace covers all 172 opcodes in {n} clocks")
    path = Path("board/sable.bin")
    if args.update_board:
        path.write_bytes(packed)
    elif packed != path.read_bytes():
        raise AssertionError("board/sable.bin differs from generated trace")
    test_board(path)
