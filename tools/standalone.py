#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Emit portable, single-file HDL for synthesis and the factorial simulation."""
from pathlib import Path

SOURCES = ("integer.v", "float.v", "numeric.v", "project.v")
ROM = Path("examples/rom")
BUILD = Path("build")
CHIP = """// SPDX-License-Identifier: Apache-2.0
// Sable, WebAssembly 1.0 for Tiny Tapeout. Top module tt_um_wasm1_sable.
// Combined from the four chip sources. See docs/bus.md in the project
// archive for the required external storage and validated module ABI.
// Use this file alone in place of the four source files.
"""
DEMO = """// SPDX-License-Identifier: Apache-2.0
// Sable standalone simulation. This file contains the chip, an external
// memory controller, the factorial module, and a self-checking testbench.
// Run from an empty directory with Icarus Verilog.
//   iverilog -g2012 -s store_tb -o demo wasm1-demo.v
//   vvp demo
// To record the interface signals in sable-demo.vcd, use vvp demo +waves.
// Expected output includes PASS 10! = 3628800.
// For synthesis use only wasm1-core.v or the four sources in info.yaml.
`timescale 1ns/1ps
`define SABLE_DEMO
"""


def replace_once(text, target, replacement):
    if text.count(target) != 1:
        raise ValueError("Expected one occurrence of " + target)
    return text.replace(target, replacement)


def main():
    BUILD.mkdir(exist_ok=True)
    modules = "".join(f"\n// File src/{file}\n" + (Path("src") / file).read_text()
                      for file in SOURCES)
    (BUILD / "wasm1-core.v").write_text(CHIP + modules + "`default_nettype wire\n")

    # Retain the ROM contents byte for byte, including all zero-initialized slots.
    image = bytes.fromhex((ROM / "sable.hex").read_text())
    layout = (ROM / "sable_layout.vh").read_text().rstrip()
    if f"IMAGE_BYTES = {len(image)};" not in layout:
        raise ValueError("ROM and layout are inconsistent")
    init = ["    integer init_index;", "    initial begin",
            "        for (init_index = 0; init_index < IMAGE_BYTES; init_index = init_index + 1)",
            "            rom[init_index] = 0;"]
    init.extend(f"        rom[{n}] = 8'h{value:02x};" for n, value in enumerate(image) if value)
    init.append("    end")
    store = Path("fpga/sable_store.v").read_text()
    store = replace_once(store, '    `include "sable_layout.vh"', layout)
    store = replace_once(store, '    initial $readmemh("sable.hex", rom);', "\n".join(init))
    testbench = Path("test/store_tb.v").read_text()
    (BUILD / "wasm1-demo.v").write_text(
        DEMO + modules + "\n" + store + "\n" + testbench +
        "`undef SABLE_DEMO\n`default_nettype wire\n")


if __name__ == "__main__":
    main()
