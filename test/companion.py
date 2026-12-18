"""Run the FPGA backing store and the chip in a single Icarus simulation."""
# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import subprocess
from fpga import emit
from sable import Module

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build" / "companion"
SOURCES = [*sorted((ROOT / "src").glob("*.v")),
           ROOT / "fpga/sable_store.v", ROOT / "test/store_tb.v"]


def check(name, source, entry, args, expected=0, status=0, **kwargs):
    work = BUILD / name
    work.mkdir(parents=True, exist_ok=True)
    print(name, flush=True)
    subprocess.run(["wat2wasm", "-", "-o", "image.wasm"], cwd=work,
                   input=source.encode(), check=True)
    emit(Module(work / "image.wasm"), entry, args, work, **kwargs)
    if name == "factorial":
        for f in ("sable.hex", "sable_layout.vh"):
            if (ROOT / "examples/rom" / f).read_bytes() != (work / f).read_bytes():
                raise AssertionError(f"regenerate examples/rom/{f} with tools/fpga.py")
    subprocess.run(["iverilog", "-g2012", "-s", "store_tb", "-o", "run", *SOURCES],
                   cwd=work, check=True)
    subprocess.run(["vvp", "run", f"+result={expected:x}", f"+status={status:x}"],
                   cwd=work, check=True)


if __name__ == "__main__":
    fac = (ROOT / "examples/factorial.wat").read_text()
    check("factorial", fac, "fac", [10], 3628800)
    check("small-stack", fac, "fac", [5], status=10, values=1)
    check("length", (ROOT / "examples/length.wat").read_text(),
          "length", [], 0x4014000000000000)
    check("trapped-start", """(module
      (func (export "f") (result i32) i32.const 1)
      (func $init unreachable) (start $init))""", "f", [], status=1)
    # Start overwrites both argument slots, grows memory, stores unaligned
    # data and changes a global. Only the argument slots should be restored.
    check("grow", """(module (memory 0 2) (global $n (mut i32) (i32.const 0))
      (func (export "sum") (param i32 i32) (result i32)
        local.get 0 local.get 1 i32.add global.get $n i32.add
        i32.const 5 i32.load i32.add memory.size i32.add
        i32.const 1 memory.grow i32.add)
      (func $init i32.const 1 memory.grow drop
        i32.const 5 i32.const 32770 i32.store i32.const 7 global.set $n)
      (start $init))""", "sum", [70, 2], 32849, pages=1)
