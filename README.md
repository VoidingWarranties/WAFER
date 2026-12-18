# Sable • WebAssembly 1.0 for Tiny Tapeout

Sable is a synthesizable Verilog execution core targeting **SkyWater 130 nm,
6×2 Tiny Tapeout tiles, 10 MHz**. It fetches unmodified Wasm instruction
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
[Verification and layout](docs/verification.md)

## Try it

With only GNU Make and Icarus Verilog installed, run `make demo-hdl`.
The test connects the chip and FPGA RTL, using the checked-in
[factorial ROM](examples/rom/). After a reset during a bus transfer it
runs 10! twice and checks for `0000000000375f00` (3,628,800) and status 0.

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
| [src/project.v](src/project.v) | Tiny Tapeout wrapper, byte bus, instruction and stack controller |
| [src/numeric.v](src/numeric.v) | Shared arithmetic datapath, shifts, division, square root, rounding and conversion |
| [src/integer.v](src/integer.v) | Integer decode, predicates, divide faults and bit-pattern operations |
| [src/float.v](src/float.v) | Binary32 and binary64 unpacking, predicates and special values |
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
