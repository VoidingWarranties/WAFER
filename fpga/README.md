# FPGA backing store

`wafer_store.v` connects to the Tiny Tapeout pins. It supplies storage for
one closed Wasm module, handles the optional start function and captures
the export's return value. The FPGA and ASIC share one rising-edge clock.
After building the ROM image, the system runs entirely in hardware. The
FPGA is separate from the four Verilog files in the Tiny Tapeout project.

## Run in simulation

For the checked-in factorial ROM only, run `make demo-hdl` with GNU Make
and Icarus Verilog. To rebuild it, follow the application example below
using `--out examples/rom` in place of `--out build/app`.

From the repository root with WABT, Python, Icarus, Verilator and Yosys on
PATH, use the following commands.

```sh
make companion
make companion-synth
```

The first command connects the two RTL designs, interrupts an active
transaction with reset and executes each case twice. It checks factorial,
an undersized external stack, the floating-point length example, a start
function that traps and a start function that grows memory and overwrites
the argument slots. The second command synthesizes **just the controller**
for iCE40 and repeats factorial with the mapped FPGA netlist. Use
`YOSYS_DATDIR=/path/to/share/yosys` if the iCE40 simulation library is
installed outside the standard directory. With a powered Sky130 netlist
and `PDK_ROOT` set, `make companion-gates` simulates both mapped devices
together. See [the gate simulation instructions](../docs/verification.md).

`make companion-route` uses nextpnr-ice40 to estimate the controller's
placement and timing on an iCE40HX8K in the CT256 package. Install the
device database too (`nextpnr-ice40-chipdb` on Debian). Check that
`nextpnr-ice40 --help` lists `--hx8k`. To select a different executable,
set `NEXTPNR_ICE40` to its absolute path when invoking Make. The factorial
image used 482 logic cells and six RAMs at the requested 10 MHz in
nextpnr 0.7. I/O pins are assigned automatically for this experiment.
Only internal timing is checked. This command does not generate a
board programming file.

## Prepare another application

```sh
mkdir -p build/app
wat2wasm examples/factorial.wat -o build/app/program.wasm
python3 tools/fpga.py build/app/program.wasm fac 10 --out build/app
cd build/app
yosys -p 'read_verilog ../../fpga/wafer_store.v; synth_ice40 -top wafer_store -json host.json'
```

The generator takes the module, function export, and zero or more argument
bit patterns. It writes `wafer_layout.vh` and `wafer.hex`. Compile from
that directory so the HDL tools can find both files. They describe
storage and contain the original module bytes. No instruction results or
execution traces are embedded. Only trusted, validated modules without
imports are supported by this controller.

| Option | Default | Meaning |
|---|---|---|
| `--values` | 64 | 64-bit value, argument and local slots |
| `--controls` | 32 | 64-bit label and call records |
| `--pages` | Initial memory size | Total pages to back, including future growth |

The controller uses a synchronous byte RAM and an initialization ROM.
Space for the block map is indexed directly by PC. The generator caps
each array at 16 MiB. The chosen device must have enough memory for the
image. Even one Wasm page consumes 64 KiB of RAM. To keep the small
factorial example portable it declares no linear memory. With the default
stacks, its 1,214-byte image mapped to six iCE40 4-Kbit RAM blocks total,
354 LUT4s and 169 flip-flops in Yosys 0.52. Actual resources vary with
the application and synthesis tool.

## Integration

| Controller signal | Connection |
|---|---|
| `clk` | Same clock as the selected chip project |
| `reset_n` | Active-low synchronous system reset, at least two rising edges |
| `core_rst_n` | Chip project reset, driven by the controller |
| `tx[7:0]` | Chip `uo[7:0]` |
| `flags[7:2]` | Chip `uio[7:2]` |
| `rx[7:0]` | Chip `ui[7:0]` |
| `handshake[1:0]` | Chip `uio[1:0]` |
| `done` | High after the export finishes or either invocation traps |
| `status[7:0]` | Zero on success, otherwise a [trap code](../docs/bus.md#halt-codes) |
| `result[63:0]` | Result bits on successful completion, zero for void or trap |

Select the project and release all competing drivers before driving the
chip. Supply board-specific pin constraints, voltage compatibility and
clock and I/O timing constraints. For example, a wrapper can consume the
64-bit result internally and drive a few LEDs. This design has been
simulated and synthesized. It has no board-specific pin assignment or
electrical verification.

Reset reloads a fresh instance from ROM in two clocks per byte. After a
successful start, only the argument bytes are restored. The controller
preserves memory and globals, resets the core and selects the requested
export. The final outputs stay stable until system reset. Access beyond
the configured stack allocation returns bus fault 10. Growth beyond the
configured page capacity returns Wasm's i32 −1.

## Booting unprepared binaries

The [firewall](wafer_guard.v) separates private boot storage, preparation,
start and invocation. Compile it with `WAFER_TREE_BOOT` for the
[verified evaluator](../formal/compiler/README.md). Its private backend
stores an immutable program, input snapshots and a finite heap of pairs.
The default configuration uses the [C boot protocol](guard.md). These
two configurations have different memory permissions. Use
`make tree-station-test` to connect the evaluator, actual RTL pins
and an extracted controller. See [the station](../formal/station/README.md)
for the external memory requirements. The closed example above keeps
its single-image ROM.

The proof covers the [guard circuit](../formal/guard/README.md) and
the specified storage service. A board still needs working physical
memory, a host and a way to seal the chosen inputs.
