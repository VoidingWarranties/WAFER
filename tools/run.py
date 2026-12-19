#!/usr/bin/env python3
"""Run a validated module through the pin-level Verilator model."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import ctypes as ct
from functools import lru_cache
from pathlib import Path
from sable import Bus, Module, Trap

U = ct.c_uint64
ACCESS = ct.CFUNCTYPE(ct.c_int, ct.c_int, ct.c_uint32, ct.POINTER(U), ct.c_int)


@lru_cache
def library(gates=False):
    folder = "sky130" if gates else "rtl"
    lib = ct.CDLL(str(Path(__file__).resolve().parents[1] / "build" / folder / "libsable.so"))
    if gates and lib.compared_pins() != 24:
        raise RuntimeError("gate library needs the 24-bit comparison enabled")
    lib.invoke.argtypes = [ACCESS, ct.POINTER(U), U, ct.c_uint32]
    lib.invoke.restype = ct.c_int
    return lib


class Simulator:
    def __init__(self, seed=0, limit=None, trace=False, *, gates=False, boot=False,
                 checked_boot=False, tree_boot=False):
        if limit is None:
            limit = 3_000_000_000 if tree_boot else 100_000_000
        if not 0 <= limit < 1 << 64:
            raise ValueError("cycle limit must fit an unsigned 64-bit counter")
        self.seed, self.limit, self.trace = seed, limit, trace
        self.gates = gates
        self.boot = boot or checked_boot or tree_boot
        self.tree_boot = tree_boot
        self.tree_stats = None
        self.checked_boot = checked_boot
        self.checked_reports = [0] * 7
        self.boot_cycles = 0
        self.boot_executed = set()
        self.controller = None
        self.cycles = 0
        self.executed = set()

    def instantiate(self, binary, imports=None):
        if self.boot:
            from boot import Controller
            if self.tree_boot:
                from treeboot import run_loader
                self.controller = Controller(self, run_loader)
            else:
                self.controller = Controller(self)
            return self.controller.instantiate(binary, imports)
        m = Module(binary, imports)
        if m.start is not None:
            self.invoke(m, m.start)
        return m

    def invoke(self, module, entry, args=()):
        bus = Bus(module, entry, args, lambda f, a: self.invoke(f.owner, f, a))
        return self._drive(bus)

    def _drive(self, bus, *, loader=False):
        errors = []

        @ACCESS
        def access(header, addr, value, flags):
            space = header & 15
            size = 1 + ((header >> 4) & 7)
            try:
                if header & 128:
                    bus.write(space, addr, size, value[0])
                else:
                    value[0] = bus.read(space, addr, size)
                    if flags & 128:
                        (self.boot_executed if loader else self.executed).add(value[0])
                        if self.trace:
                            print(f"pc={addr:08x} op={value[0]:02x}")
                return 0
            except BaseException as e:
                errors.append(e)
                return 1

        cycles = U()
        status = library(self.gates).invoke(access, ct.byref(cycles), self.limit, self.seed)
        self.cycles += cycles.value
        if loader:
            self.boot_cycles += cycles.value
        if status == -8:
            raise RuntimeError(f"gate and RTL output mismatch at clock {cycles.value}")
        if errors:
            raise errors[0]
        if status == -7 and loader:
            from boot import BootTimeout
            raise BootTimeout(f"boot cycle limit {self.limit}")
        if status < 0:
            raise RuntimeError("cycle limit" if status == -7 else f"pin error {status}")
        if status:
            raise Trap(status)
        return bus.result()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("module")
    p.add_argument("export")
    p.add_argument("bits", nargs="*", type=lambda s: int(s, 0), help="argument bits")
    p.add_argument("--seed", type=int, default=0, help="nonzero for random bus stalls")
    p.add_argument("--limit", type=int, help="per-invocation clock budget")
    p.add_argument("--trace", action="store_true")
    p.add_argument("--gates", action="store_true", help="use the netlist built by make gate-sim")
    loader = p.add_mutually_exclusive_group()
    loader.add_argument("--boot", action="store_true", help="run the compact Wasm loader on the core")
    loader.add_argument("--tree-boot", action="store_true",
                        help="clock the verified Wasm evaluator and frozen tree program (slow)")
    p.add_argument("--checked-boot", action="store_true",
                   help="run boot and require agreement with the extracted Rocq checker")
    options = p.parse_args()
    sim = Simulator(options.seed, options.limit, options.trace, gates=options.gates,
                    boot=options.boot, checked_boot=options.checked_boot, tree_boot=options.tree_boot)
    try:
        mod = sim.instantiate(options.module)
        answer = sim.invoke(mod, options.export, options.bits)
        print("void" if answer is None else f"{answer} (0x{answer:x})")
        print(f"{sim.cycles} clocks including reset and start")
        if sim.boot:
            print(f"{sim.boot_cycles} loader clocks")
        if sim.tree_stats is not None:
            print(sim.tree_stats)
    except Trap as e:
        p.exit(1, f"trap {e.code} ({e}) after {sim.cycles} clocks\n")
