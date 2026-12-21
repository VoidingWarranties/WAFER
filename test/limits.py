#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Hit exact stack capacities through the public pins with valid Wasm binaries."""
from unittest.mock import patch
import argparse

from integration import assemble
from run import Simulator
from wafer import Bus, Module, Trap


class Meter(Bus):
    """Observe record indices after reading complete address headers."""
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.peak = {2: len(self.params), 3: 0}

    def write(self, space, addr, size, value):
        if space in self.peak:
            cap = 65535 if space == 2 else 32767
            if size != 8 or addr >= cap:
                raise AssertionError(f"Illegal stack write {(space, addr, size)}")
            self.peak[space] = max(self.peak[space], addr + 1)
        super().write(space, addr, size, value)

    def read(self, space, addr, size):
        if space in self.peak and (size != 8 or addr >= self.peak[space]):
            raise AssertionError(f"Illegal stack read {(space, addr, size)}")
        return super().read(space, addr, size)


def check(sim, module, name, args, expected, peak):
    used = []

    def connect(*a, **k):
        used.append(Meter(*a, **k))
        return used[-1]

    start = sim.cycles
    with patch("run.Bus", connect):
        try:
            result = sim.invoke(module, name, args)
        except Trap as e:
            if e.code != 9:
                raise
            result = "stack exhausted"
    bus, = used
    observed = (bus.peak[2], bus.peak[3])
    if result != expected or observed != peak:
        raise AssertionError((name, args, result, observed, expected, peak))
    print(f"PASS {name} {args} -> {result}, {observed[0]} value slots, "
          f"{observed[1]} control slots, {sim.cycles - start} clocks", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--gates", action="store_true", help="also compare against make gate-sim")
    sim = Simulator(seed=0xf17, gates=p.parse_args().gates)
    # WABT compresses each local group to one count and one type. Each
    # function's declared locals occupy the maximum descriptor field.
    group = "i32 " * 32767
    values = Module(assemble(f'''(module
      (func $inner (result i32) (local {group}) local.get 32766)
      (func (export "fit") (result i32) (local {group})
        call $inner i32.const 42 i32.add)
      (func (export "full") (result i32) (local {group})
        i32.const 42 call $inner i32.add))'''))
    check(sim, values, "fit", [], 42, (65535, 2))
    check(sim, values, "full", [], "stack exhausted", (65535, 2))
    try:
        Module(assemble(f"(module (func (local {group} i32)))"))
    except OverflowError as e:
        if "frame capacity" not in str(e):
            raise
        print("PASS loader rejects 32768 declared locals", flush=True)
    else:
        raise AssertionError("Oversized local count would alias the result flag")
    # Each recursive call retains exactly one frame and one parameter.
    # Branching to the implicit function label avoids an extra block.
    depth = Module(assemble('''(module
      (func $down (export "down") (param i32) (result i32)
        i32.const 42 local.get 0 i32.eqz br_if 0 drop
        local.get 0 i32.const 1 i32.sub call $down))'''))
    check(sim, depth, "down", [32766], 42, (32769, 32767))
    check(sim, depth, "down", [32767], "stack exhausted", (32769, 32767))
    print(f"PASS exact stack bounds in {sim.cycles} clocks")


if __name__ == "__main__":
    main()
