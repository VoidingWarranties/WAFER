# WAFER: Wasm ASIC Formal Equivalence and Refinement

*A WebAssembly 1.0 ASIC formally verified from spec to transistors*

WAFER is a synthesizable Verilog execution core with two **10 MHz** Tiny
Tapeout builds, [SKY 27a](targets/sky27a/) (3×4 tiles) and
[IHP 27a](targets/ihp27a/) (4×2 tiles). It fetches unmodified Wasm instruction
bytes and implements all 172 WebAssembly 1.0 opcodes. Integer and
floating-point arithmetic run in hardware.

The design trades speed for silicon area. The chip holds its control and
arithmetic registers. A synchronous external store supplies code, stack
slots, globals, a function table and linear memory over the standard Tiny
Tapeout pins. The processor can run a fixed Wasm program first to validate
a guest module, locate block boundaries and bind imports. The external
controller builds and protects the instance and publishes it after start
succeeds. Direct entry into a guest requires a trusted, validated image.
**The chip needs this external hardware to run.**

[Datasheet](docs/info.md) · [Architecture](docs/architecture.md) ·
[Bus and module ABI](docs/bus.md) · [FPGA controller](fpga/README.md) ·
[Demo board](board/README.md) ·
[Results by milestone](docs/results.md) ·
[Verification](docs/verification.md) ·
[Physical results and electrical limits](docs/implementation.md)

The [Kôika processor](formal/rtl/Processor.v) generates
[the synthesizable Verilog](src/wafer.v). Each [release proof](formal/release/)
connects that circuit to the target’s own routed layout and gate netlist
for every post-reset pin trace. The [proof build](formal/README.md) follows the
[implementation and verification plan](docs/plan.md) ([plan PDF](docs/plan.pdf)).

## Verification and boot

[`WAFERRelease.wafer`](formal/theories/WAFERRelease.v) links the
[layout and the two clients](formal/release/theorem.md). It covers the source bytes,
finite loader storage, guarded handoff, optional start, and completed
and in-progress guest calls on the digital macro. It uses the
[reviewed WasmCert v1.0 model](formal/model/README.md), which contains
semantic corrections to the upstream release. One profile implements a
typed host service. A [second profile](formal/theories/TreeEnvironment.v)
accepts existing objects under a catalog agreement and an external
service contract. [`HostedSystem.wafer`](formal/theories/HostedSystem.v)
adds directly imported start functions and re-exported imports to
that profile. Both assume conforming storage and electrical
conditions. The [hierarchical layout checks](formal/layout/README.md)
and [transistor contracts](formal/devices/README.md) cover the pinned
SKY130 geometry. [`IhpRelease.wafer`](targets/ihp27a/rocq/port/theories/IhpRelease.v)
instantiates the same release contract on the routed IHP 27a macro.
Both proofs use digital switch models. Fabrication, analog behavior,
the surrounding shuttle and board hardware require separate evidence.

| Goal | Command after [toolchain setup](formal/README.md) |
|---|---|
| Replay the pilot and its mutation check | `make rocq-pilot rocq-audit` |
| Check the [SKY 27a proof record](targets/sky27a/rocq/evidence.md) | `make release-evidence` |
| Replay the full SKY 27a proof | `make rocq-wafer` |
| Check the [IHP 27a proof record](targets/ihp27a/rocq/) | `make -C targets/ihp27a/rocq verify` |
| Replay the full IHP 27a proof with the pinned IHP files | `env -u PDK_ROOT make -C targets/ihp27a/rocq replay` |
| Replay the pinned physical proof and addition guest | `make rocq-release` |
| Check [switch traces and physical pad dialogues](formal/layout/waveforms.md) | `make rocq-metal` |
| Regenerate the verified boot program and replay the integrated proof | `make rocq-tree` |
| Check the exact demo trace, [opcode and error coverage](docs/opcodes.md) | `make rocq-board` |
| Replay the imported-start and re-export proofs with a monitored host | `make rocq-mailbox` |
| Check a candidate with the verified evaluator, time limits and calls | [Single-module proof](formal/corpus/arena.md) |
| Check the WG binaries with the evaluator and the shared scripts | `make rocq-profiles rocq-relay CORE=…` |
| Exercise the extracted services with the simulated processor and firewall | `make station-test tree-station-test` |
| Check one candidate on the faster boot path | [Certificate instructions](formal/corpus/README.md) |

The [verified evaluator](formal/compiler/README.md) has a proof for
arbitrary inputs within its transport bounds, including rejection and
capacity outcomes. It costs about 143 seconds of active clocks at 10 MHz
to prepare the 39-byte addition module. Running the guest takes 286
clocks. The [C loader](boot/README.md) takes 470,822 active clocks to
prepare that module. It uses a separate checked receipt mechanism and
concrete run certificates. Both loaders execute Wasm 1.0 on the same
processor.

## Kôika build

The 3×4 layout measures 508.76 × 511.36 µm. It has 619 mapped flip-flops
and 50,713 placed instances including fillers and taps. It passed all
19 Tiny Tapeout prechecks locally and all nine signoff corners at 10 MHz.
Worst setup and hold slack were +68.6625 ns and +0.0730 ns.
The maximum fanout of 10 meets the signoff limit with zero spare loads.
The separate placement target was 8. Delayed simulations of the
31,233-clock board trace passed at all nine corners.

The [integration and verification guide](docs/guide.pdf) covers the pinout,
boot waveform, store map, loader choices, timing margins and proof scope
of this Kôika build. Run `make guide` to rebuild `build/guide.pdf` from
[the Typst source](docs/guide.typ) with Typst 0.13.1, Open Sans and DejaVu
Sans Mono.

For a quick C-loader simulation use
`python3 tools/run.py --boot module.wasm export` after `make sim`.
Use `--checked-boot` after `make sim boot-checker` to check each receipt.
For the evaluator use `--tree-boot` after `make sim tree-store`.
These simulations use Python backing stores. The [standalone services](formal/station/README.md)
use controllers extracted from Rocq and the external Verilog firewall.

## Verification results

Kôika is the only processor source. `make formal` runs 13 Yosys SAT
checks with 229 assertions against the generated processor and its
numeric test module. `make mutations` runs those checks first, then
requires a counterexample for one injected fault per monitor. These
checks work in a shallow checkout or a source archive.

For the original state encoding and schedule, [an optional Git
comparison](docs/verification.md#historical-comparison) checks the
generated RTL against the processor at `5651a31`.

The RTL and loader passed all **19,270 commands** in the 73 WG 1.0 core
tests. Repeating the suite with the SKY130 gates produced identical
results. All 24 output bits matched the RTL on each of 741,217,063 clocks.
A separate equivalence check covered every flip-flop input and output pin.

The SKY130 layout passed all 19 Tiny Tapeout prechecks locally, Magic DRC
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

This prints `PASS 10! = 3628800`. Open `wafer-demo.vcd` in a waveform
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
| Opcode decode, signed and unsigned LEB, little-endian float immediates | Immutable module source, boot image and import catalog |
| Validation, linking and preparation when running a Wasm loader | Private workspace, record staging, instance storage and handoff |
| Operand and control stack management, branches, calls and return | Storage for records, raw code and block boundary map |
| i32, i64, f32, f64, comparisons and conversions | Initial globals, function descriptors, structural signature IDs and table data |
| Memory bounds, access width, sign extension, size and grow decisions | Zero-filled storage and host functions |
| Halt, traps and byte-bus handshake | Clock, reset and entry selection |

The target is the W3C WebAssembly Core 1.0 recommendation (`wg-1.0`),
including mutable global import/export. No SIMD, threads, bulk memory,
multi-value, reference-types instructions, tail calls, saturating truncation,
sign-extension opcodes or other proposal instructions. WASI is not part of
the core. The implementation has these finite resource limits.

- The execution ABI can address a module up to 4,294,967,295 bytes. PC
  zero is reserved for imports. Both fixed boot profiles limit candidate
  and catalog inputs to 1 MiB each and apply additional workspace bounds.
- 65,535 live 64-bit value slots, shared by locals, parameters and operands.
- 32,767 live control slots shared by calls and labels. A descriptor holds
  up to 65,535 parameters and 32,767 additional locals. Stack exhaustion
  reports resource status 9. The loader rejects oversize descriptors.
- One linear memory of up to 65,536 pages (4 GiB) and one function table.
  Practical capacity depends on the backing store. One active invocation
  per core. No interrupts or operating system.

## Files and tapeout

The [layout index](https://jordanhorwich.com/WAFER/) lists each physical
implementation. Open the [SKY 27a viewer](https://jordanhorwich.com/WAFER/sky27a/)
or the [IHP 27a viewer](https://jordanhorwich.com/WAFER/ihp27a/) to explore
the routed chips in 3D or download the GDS files from the index.

Both shuttles use the same RTL. The target directories hold the tile
selection, physical constraints, layout, release evidence and verification
scripts. Both targets keep their layout in `gds/`, pin abstract
in `lef/` and gate netlist in `gl/`. Each workflow stages its own
`info.yaml` in the runner checkout.

| Target | Process | Tiles | Project inputs | Checks |
|---|---|---|---|---|
| [SKY 27a](targets/sky27a/) | SKY130A | 3×4 | [Metadata](targets/sky27a/info.yaml) · [Constraints](targets/sky27a/src/) | [Workflow](.github/workflows/sky27a.yaml) · [Proof](targets/sky27a/rocq/) |
| [IHP 27a](targets/ihp27a/) | SG13CMOS5L | 4×2 | [Metadata](targets/ihp27a/info.yaml) · [Constraints](targets/ihp27a/src/) | [Workflow](.github/workflows/ihp27a.yaml) · [Proof](targets/ihp27a/rocq/) |

Both workflows use Tiny Tapeout’s `custom_gds` action to package the
reviewed layout, then run precheck and test the downloaded gate netlist.
Changes to the shared RTL invalidate both packages. To rerun SKY130
placement and routing, select **Rebuild from RTL** in the manual
**SKY 27a** workflow. The [Pages site](.github/pages/) publishes both
targets together after their checks pass on the default branch.

| File | Purpose |
|---|---|
| [formal/rtl](formal/rtl) | Kôika processor, schedule, compiler proof and Verilog generator |
| [src/wafer.v](src/wafer.v) | Generated Tiny Tapeout synthesis input |
| [formal/theories](formal/theories) | Rocq proofs from binary decoding through execution and physical implementation |
| [formal/compiler](formal/compiler) | Verified evaluator, image generation and indexed storage |
| [formal/corpus](formal/corpus) | Reproducible inputs and concrete execution certificates |
| [formal/rtl/numeric_test.v](formal/rtl/numeric_test.v) | Generated numeric module for SAT checks, differential tests and TestFloat |
| [test](test/) | Shared processor and numeric monitors, mutation tests and simulation |
| [tools/wafer.py](tools/wafer.py) | Module loader, linker and reference backing store |
| [fpga/wafer_store.v](fpga/wafer_store.v) | Optional external hardware backing store |

Before submission, check the author and optional Discord handle in the
target’s `info.yaml`, the project name, the shuttle template and the tile
budget. Run the workflows on the exact revision to be submitted. This
project does not reserve a shuttle slot or submit an order.

Licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE).
