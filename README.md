# Sable • WebAssembly 1.0 for Tiny Tapeout

Sable is a synthesizable Verilog execution core targeting **SkyWater 130 nm,
3×4 Tiny Tapeout tiles, 10 MHz**. It fetches unmodified Wasm instruction
bytes and implements all 172 WebAssembly 1.0 opcodes. There is no embedded
software interpreter or host arithmetic fallback.

The design trades speed for silicon area. The chip holds its control and
arithmetic registers. A synchronous external store supplies code, stack
slots, globals, a function table and linear memory over the standard Tiny
Tapeout pins. A loader validates and instantiates the binary, locates block
boundaries and binds imports. Only use trusted, validated store images.
**The chip needs this external hardware to run.**

[Datasheet](docs/info.md) · [Architecture](docs/architecture.md) ·
[Bus and module ABI](docs/bus.md) · [FPGA controller](fpga/README.md) ·
[Demo board](board/README.md) ·
[Verification](docs/verification.md) ·
[Physical results and electrical limits](docs/implementation.md)

The [Kôika processor](formal/rtl/Processor.v) generates
[the synthesizable Verilog](src/sable.v). The [proof build](formal/README.md)
tracks the [implementation and verification plan](docs/plan.md) ([PDF](docs/plan.pdf)).
The [routed Kôika build](formal/release/README.md) includes the exact
[layout and gate files](formal/release/route.zip). Run `make rocq-release`
to replay the physical proofs and the end-to-end addition example.
The compiled circuit and netlist agree for all post-reset pin traces.
The general Wasm refinement and validator correctness proofs remain open.

## Kôika build

The 3×4 layout measures 508.76 × 511.36 µm. It has 619 mapped flip-flops
and 50,713 placed instances including fillers and taps. It passed all
19 Tiny Tapeout prechecks locally and all nine signoff corners at 10 MHz.
Worst setup and hold slack were +68.6625 ns and +0.0730 ns.
The maximum fanout of 10 meets the signoff limit with zero spare loads.
The separate placement target was 8. Delayed simulations of the
31,233-clock board trace passed at all nine corners.

The original hand-written Verilog remains available for comparisons.
The linked guide, layout images and reference results below describe
that earlier revision.

The [integration guide](docs/guide.pdf) includes the pinout, boot waveform,
store map and timing tables. Run `make guide` to rebuild `build/guide.pdf`
from [the Typst source](docs/guide.typ) with Typst 0.13.1, Open Sans and
DejaVu Sans Mono.

See the [layout and verification figures](docs/sable-figures.pdf) for the
cell placement, wiring layers and reference package. To highlight individual
parts of the processor, download the [placement explorer](docs/sable-explorer.svg)
and open it in a browser.

The [boot ROM](boot/README.md) now runs on the processor. Enable it with
`python3 tools/run.py --boot module.wasm export` after `make sim`.
`make rocq-boot` checks the exact loader image, WasmCert typing,
instantiation and entry point. This is separate from proving every
possible guest validation decision.

## Reference results

The RTL and loader passed all **19,270 commands** in the 73 WG 1.0 core
tests. Repeating the suite with the routed gate logic produced identical
results. All 24 output bits matched the RTL on each of 741,217,063 clocks.
A separate equivalence check covered every flip-flop input and output pin.

The layout passed all 19 Tiny Tapeout prechecks locally, Magic DRC
and Netgen LVS. Routing and antenna checks found zero violations.
At 10 MHz, [all nine corners](docs/implementation.md#electrical-review)
met setup, hold, transition, capacitance and fanout limits. Run
`make signoff` to check the reports after hardening. No shuttle slot
has been reserved. This design has not been tested on silicon.

## Try it

With only GNU Make and Icarus Verilog installed, run both examples from
the project directory.

```sh
make demo-hdl
make replay-hdl
```

The first connects the chip and FPGA RTL using the checked-in
[factorial ROM](examples/rom/). After a reset during a bus transfer it
runs 10! twice and checks for `0000000000375f00` (3,628,800) and status 0.

The second drives a saved set of input pin values. It checks every
clock against the demo board vectors and verifies that the chip fetched
all 172 Wasm 1.0 opcodes. Neither test requires Python, WABT or an FPGA.

For a portable copy, `make standalone` uses Python 3 and Icarus to
produce two individual files. Use `build/wasm1-core.v` alone for the
synthesizable Verilog-2005 chip. It uses the generated Kôika circuit.
`build/wasm1-demo.v` contains the chip, external store, initialized
factorial ROM and testbench. Copy that simulation file to any empty
directory and run the following.

```sh
iverilog -g2012 -s store_tb -o demo wasm1-demo.v
vvp demo +waves
```

This prints `PASS 10! = 3628800`. Open `sable-demo.vcd` in a waveform
viewer, or omit `+waves` to skip recording. The clock is 10 MHz. Each
complete run, including the controller's ROM copy, takes 12,426 clocks.

On Linux, install Python 3.11 or 3.12, GNU Make, a C++20 compiler, Icarus
Verilog, Verilator 5, Yosys and WABT. The commands below use a virtual
environment for cocotb. The loader calls `wasm-validate` from WABT.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r test/requirements.txt
make demo
make check
make formal
```

The first demo computes 10! with random bus stalls and prints 3,628,800.
The second uses a start function, unaligned loads, a table and f64 arithmetic
to compute the length of (3, 4). The returned double is 5.0, printed as
`0x4014000000000000`.

With Clang and its Wasm linker installed, `make demo-c CLANG=clang-19`
compiles [a CRC-32 checksum](examples/checksum.c) for `wasm32 -mcpu=mvp`
and executes the binary with both the Python and FPGA stores. Both check
that the input `123456789` produces `0xcbf43926`.

To run a different closed module, supply a function export and its arguments
as integer bit patterns. The model prints result bits and elapsed clocks.

```sh
make sim
wat2wasm examples/factorial.wat -o build/factorial.wasm
python3 tools/run.py build/factorial.wasm fac 6 --trace
```

For imports or persistent state, supply typed objects to the Python API.
The simulator steps the same RTL via a shared library and communicates
only through external pins. Each `invoke` resets the execution engine while
retaining module state. Instantiation runs the optional start function once.

```sh
PYTHONPATH=tools python3 - <<'PY'
from run import Simulator
sim = Simulator(seed=11)
module = sim.instantiate("build/factorial.wasm")
assert sim.invoke(module, "fac", [6]) == 720
assert sim.invoke(module, "fac", [0]) == 1
PY
```

See [integration tests](test/integration.py) for function and global imports
and [the WG suite harness](test/spec.py) for linking several instances.

For an all-HDL system, `make companion` connects the core to an external
synchronous FPGA store. `make companion-synth` maps that controller to
iCE40 and simulates it with the core. The [FPGA guide](fpga/README.md)
explains how to generate a ROM for another closed Wasm program.

For first silicon, the [MicroPython board check](board/README.md#check-every-opcode-on-a-new-chip)
compares 31,233 clocks of pin activity against the same all-opcode trace
used for gate-level simulation. The test script and binary vectors are
in `board/`.

## Hardware scope

| Implemented on the chip | Supplied by the environment |
|---|---|
| Opcode decode, signed and unsigned LEB, little-endian float immediates | Binary section decoding, validation, import resolution and instantiation |
| Operand and control stack management, branches, calls and return | Storage for records, raw code and block boundary map |
| i32, i64, f32, f64, comparisons and conversions | Initial globals, function descriptors, structural signature IDs and table data |
| Memory bounds, access width, sign extension, size and grow decisions | Zero-filled storage and host functions |
| Halt, traps and byte-bus handshake | Clock, reset and entry selection |

The target is the W3C WebAssembly Core 1.0 recommendation (`wg-1.0`),
including mutable global import/export. No SIMD, threads, bulk memory,
multi-value, reference-types instructions, tail calls, saturating truncation,
sign-extension opcodes or other proposal instructions. WASI is not part of
the core. The implementation has these finite resource limits.

- A module binary up to 4,294,967,295 bytes. PC zero is reserved for imports.
- 65,535 live 64-bit value slots, shared by locals, parameters and operands.
- 32,767 live control slots shared by calls and labels. A descriptor holds
  up to 65,535 parameters and 32,767 additional locals. Execution traps
  on stack exhaustion. The loader rejects oversize descriptors.
- One linear memory of up to 65,536 pages (4 GiB) and one function table.
  Practical capacity depends on the backing store. One active invocation
  per core. No interrupts or operating system.

## Files and tapeout

| File | Purpose |
|---|---|
| [formal/rtl](formal/rtl) | Kôika processor, schedule, compiler proof and Verilog generator |
| [src/sable.v](src/sable.v) | Generated Tiny Tapeout synthesis input |
| [formal/theories](formal/theories) | WasmCert, Kôika and SMTCoq pilot |
| [src/project.v](src/project.v), [numeric.v](src/numeric.v), [integer.v](src/integer.v), [float.v](src/float.v) | Hand-written reference RTL for equivalence and SAT harnesses |
| [tools/sable.py](tools/sable.py) | Module loader, linker and reference backing store |
| [fpga/sable_store.v](fpga/sable_store.v) | Optional external hardware backing store |
| [info.yaml](info.yaml) and [src/config.json](src/config.json) | Pinout, source manifest, die size selection and physical constraints |

The repository follows the Apache-2.0 Tiny Tapeout Sky130 Verilog
template. It includes RTL, GDS, precheck, gate-level and datasheet workflows,
plus a separate core test workflow. Before submission, set the author
and optional Discord handle in `info.yaml`, confirm the project name is
available, and check the target shuttle's current template and tile budget.
Run the workflows on the exact revision to be submitted. This project
does not reserve a shuttle slot or submit an order.

Licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE).
