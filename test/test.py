# SPDX-License-Identifier: Apache-2.0
"""Self-contained pin smoke test, identical for RTL and powered GL netlist."""
import os
import random

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge


async def execute(dut, program, expected, status=0, fail_at=None, metadata=None, host=None):
    # Raw Wasm function body at PC 1. Default signature () -> one result.
    store = {(0, 0): 0, (0, 1): (2 << 32) | 1, (6, 0): (1 << 63) | 1}
    store.update(metadata or {})
    code = bytes.fromhex("00 " + program)
    rand = random.Random(55)
    dut.rst_n.value = 0
    dut.uio_in.value = 0
    dut.ui_in.value = 0
    for _ in range(4):
        await FallingEdge(dut.clk)
    dut.rst_n.value = 1
    phase = 0
    accepted = 0
    held = None
    for cycle in range(5000):
        await FallingEdge(dut.clk)
        assert int(dut.uio_oe.value) == 0xfc
        if not dut.uio_out.value.is_resolvable or not dut.uo_out.value.is_resolvable:
            dut._log.error("cycle=%d flags=%s tx=%s", cycle, dut.uio_out.value, dut.uo_out.value)
        flags = int(dut.uio_out.value)
        tx = int(dut.uo_out.value)
        if held:
            assert (flags, tx) == held
            held = None
        if flags & 32:
            assert not (flags & 4)
            assert bool(flags & 64) == bool(status)
            assert tx == status
            if expected is not None:
                assert store[2, 0] == expected
            for _ in range(3):
                await FallingEdge(dut.clk)
                assert int(dut.uio_out.value) == flags
                assert int(dut.uo_out.value) == tx
            return
        dut.uio_in.value = 0
        if not flags & 4:
            assert not phase
            continue
        if rand.randrange(4) == 1:
            held = (flags, tx)
            dut.uio_in.value = 2  # fault ignored without ready
            dut.ui_in.value = rand.randrange(256)
            continue
        if accepted == fail_at:
            dut.uio_in.value = 3
            continue
        accepted += 1
        dut.uio_in.value = 1
        assert bool(flags & 8) == (phase == 0)
        assert bool(flags & 16) == (phase >= 5 and not write)
        if phase == 0:
            space, size, write = tx & 15, ((tx >> 4) & 7) + 1, tx >> 7
            addr = value = 0
        elif phase < 5:
            addr |= tx << (8 * (phase - 1))
        elif write:
            value |= tx << (8 * (phase - 5))
            if phase == size + 4:
                if space == 10:
                    assert host is not None
                    store[space, addr] = host(store, addr, value)
                else:
                    store[space, addr] = value
        else:
            if space == 1:
                byte = code[addr + phase - 5]
            else:
                byte = (store[space, addr] >> (8 * (phase - 5))) & 255
            dut.ui_in.value = byte
        phase = 0 if phase == size + 4 else phase + 1
    raise AssertionError("execution did not halt")


@cocotb.test()
async def pin_smoke(dut):
    dut.ena.value = 1
    cocotb.start_soon(Clock(dut.clk, int(os.getenv("TEST_PERIOD", "100")), unit="ns").start())
    # (6 * 7) then i32.store / i32.load at unaligned address 3.
    await execute(dut, "41 03 41 06 41 07 6c 36 00 00 41 03 28 00 00 0b", 42)
    # sqrt(9.0) in binary64, converted to an unsigned i64.
    await execute(dut, "44 00 00 00 00 00 00 22 40 9f b1 0b", 3)
    # An imported function grows the table and memory. The indirect call
    # returns 40 from PC 12, then memory.size supplies the other 2.
    def grow(store, function, slots):
        assert function == 1 and slots == 0
        store[0, 0] = 1 << 32
        store[0, 1] = (2 << 32) | 2
        store[8, 0] = (7 << 32) | 2
        return 0

    metadata = {(6, 1): 0, (6, 2): (1 << 63) | 12, (7, 0): 7}
    await execute(dut, "10 01 41 00 11 00 00 3f 00 6a 0b 41 28 0b", 42,
                  metadata=metadata, host=grow)
    # All ten diagnostic trap codes, with a reset between invocations.
    await execute(dut, "00 0b", None, 1)
    await execute(dut, "41 01 41 00 6d 0b", None, 2)
    await execute(dut, "41 80 80 80 80 78 41 7f 6d 0b", None, 3)
    await execute(dut, "43 00 00 c0 7f a8 0b", None, 4)
    await execute(dut, "41 ff ff 03 2f 00 00 0b", None, 5)
    await execute(dut, "41 00 11 00 00 0b", None, 6)
    await execute(dut, "41 00 11 00 00 0b", None, 7,
                  metadata={(0, 0): 1 << 32, (7, 0): 7, (8, 0): (9 << 32) | 2})
    await execute(dut, "c0 0b", None, 8)  # post-MVP opcode
    await execute(dut, "41 00 0b", None, 9,
                  metadata={(6, 0): (1 << 63) | (65535 << 32) | 1})
    await execute(dut, "41 00 0b", None, 10, fail_at=6)
    await execute(dut, "41 7f 0b", 0xffffffff)
