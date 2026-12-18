# Verification and layout

## Reproducing the tests

The local test toolchain used Linux x86-64, Python 3.12, cocotb 2.1.0,
Icarus 12 and Tiny Tapeout's Icarus 13 build, Verilator 5.032, Yosys 0.52,
GCC with C++20 and WABT 1.0.36. Install the simulator tools on PATH. For
the Python testbench use `python3 -m pip install -r test/requirements.txt`
in a virtual environment.

| Command | What it checks |
|---|---|
| `make lint` | Verilator warnings and Icarus elaboration of the complete design |
| `make smoke` | Icarus and cocotb, public interface only, including randomized stalls, table growth during a host call and all ten trap codes |
| `make integration` | Host bindings, live table growth, board driver, start, LEB boundaries, 4 GiB memory edge, atomic trapping stores and extension rejection |
| `make differential` | 100 generated exports that share memory and a mutable global, compared with WABT's independent interpreter |
| `make numeric N=100000` | 12,477,612 numeric cases with bit-exact integer and IEEE references, including traps |
| `make testfloat` | Optional independent Berkeley TestFloat and SoftFloat oracle for 42 floating-point instructions |
| `make formal` | Yosys SAT over adjacent states for pins, reset, stalls, faults, memory accesses and growth, table checks and numeric operand stability |
| `make replay` | Icarus four-state RTL compared at every clock to a deterministic Verilator trace with all 172 opcodes |
| `make companion` | Chip plus FPGA RTL, initial and mid-transfer resets, memory, indirect calls, faults and start functions |
| `make companion-synth` | iCE40 synthesis of the FPGA backing store and simulation with the chip RTL |
| `make companion-route` | Optional nextpnr-ice40 placement, routing and internal 10 MHz timing check for the FPGA backing store |
| `make demo-c CLANG=clang-19` | Freestanding C compiled with Clang and LLD 19, run on the RTL using both reference stores |
| `make sim && micropython test/micropython.py` | Optional MicroPython Unix port with ffi, demo board factorial and 31,233-clock pin check connected to Verilator |
| `make check` | Lint, shorter numeric run, integration, smoke, replay and differential tests |

The formal target checks individual transitions starting from arbitrary
register contents. For example, it compares the hardware memory check to
an independent 34-bit end-exclusive address and verifies that an invalid
store traps before a bus request. It also checks out-of-range and null
table entries and signature mismatches. This is a bounded proof of those
properties. It does not prove the entire instruction set or termination.

The differential numeric test assumes
IEEE binary32/64, default nearest-even rounding and no fast-math or
flush-to-zero. It covers directed bit patterns, every pair in the edge
set, subnormals and seeded random operands. It does not exhaust the input
space. The pin replay checks netlist consistency against the RTL. Independent
result expectations come from the numeric reference and specification tests.

To generate a different sequence of mixed operations after `make sim`,
run `PYTHONPATH=tools python3 test/differential.py --seed 27 --count 256`.
The generated WAT and binary stay in `build/` to reproduce failures.
WABT runs first in a separate process. Only the generated binary and
external store are supplied to the RTL.

### Berkeley TestFloat

The optional TestFloat test streams hexadecimal operands, expected results
and exception flags from Berkeley TestFloat 3 into the Verilated numeric
unit. It checks arithmetic, square roots, the four integral rounding modes,
ordered comparisons, precision changes and integer conversions. Floating
results are compared bit for bit, including signed zero. The checker maps
NaNs to Sable's canonical arithmetic NaN and the invalid flag on truncating
conversions to a Wasm trap. Wasm has no other observable IEEE flags.

On x86-64 Linux with GCC, use these pinned sources in a clean build tree.

```sh
git clone https://github.com/ucb-bar/berkeley-softfloat-3.git build/berkeley-softfloat-3
git -C build/berkeley-softfloat-3 checkout c7108fe3ed4138751b141840b1cc359af0f1d445
git clone https://github.com/ucb-bar/berkeley-testfloat-3.git build/berkeley-testfloat-3
git -C build/berkeley-testfloat-3 checkout 74bf63a2d9e86638794fe1a29435576028e876c1
make -C build/berkeley-softfloat-3/build/Linux-x86_64-GCC
make -C build/berkeley-testfloat-3/build/Linux-x86_64-GCC testfloat_gen
export TESTFLOAT_GEN="$PWD/build/berkeley-testfloat-3/build/Linux-x86_64-GCC/testfloat_gen"
make testfloat
make testfloat TESTFLOAT_LEVEL=2
```

The default run passed 1,316,640 vectors, using level 2 for unary operations
and level 1 for binary operations. The longer run passed **335,129,504
vectors** for all 42 instructions with level 2 throughout. The two runs
overlap, so their counts should not be added.

### WG 1.0 core suite

```sh
mkdir -p build
git clone --depth 1 --branch wg-1.0 https://github.com/WebAssembly/spec.git build/wg
make spec CORE=build/wg/test/core
```

The tested revision is `977f97014c962f7bd1291fcc6d28b41a924882bf`.
The target checks the file count, total command count and opcode coverage.
It writes a breakdown to `build/spec-report.json`. To isolate one file, use
`PYTHONPATH=tools python3 test/spec.py build/wg/test/core/if.wast` after
`make sim`. Use Python without -O, since this test code uses assertions.

The harness adapts the 1.0 WAST spelling of NaN assertions and named
element-section table indices to the WABT command-line tools. It runs
`wast2json --no-check` for test generation so negative cases are retained.
Validation, text parsing, linking and instantiation assertions exercise the
loader and WABT. Invocations drive clock, reset and pin transactions on the
Verilated top. The host can read exported globals directly. Trap messages
are matched to the diagnostic groups documented in [bus.md](bus.md).
For example, table lookup failures share a hardware status. Exhaustion
tests run until the physical stack limit. There are no skipped WAST files.

| WG command | Passed |
|---|---:|
| module | 780 |
| register | 10 |
| action | 42 |
| assert_return | 15,788 |
| assert_trap | 458 |
| assert_exhaustion | 15 |
| assert_malformed | 1,091 |
| assert_invalid | 989 |
| assert_unlinkable | 95 |
| assert_uninstantiable | 2 |
| **Total** | **19,270** |

All 73 core files passed. With the deterministic stalls in `test/spec.py`,
the model executed 741,217,063 clocks and fetched every one of the 172
distinct 1.0 opcode bytes. The separate negative decoder test changes
already validated bytes and checks that each of the remaining 84 first
bytes produces status 8. These are regression results, not a certification.

## Physical flow

Use a clean Git checkout with a commit and the Tiny Tapeout support tools
in `tt/`. The project is based on the Sky130 template for the
`ttsky27a` action. Check the template again if targeting a different shuttle.
The checked-in GitHub workflows use the official toolchain. Local steps
with Docker available are shown below. Run them in a fresh checkout, since
the hardening command replaces the previous wokwi run.

```sh
git clone https://github.com/TinyTapeout/tt-support-tools.git tt
git -C tt checkout a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd
python3 -m venv .flow
. .flow/bin/activate
python3 -m pip install -r tt/requirements.txt librelane==3.0.17
export PDK_ROOT="$HOME/.ciel"
python3 tt/tt_tool.py --check-docs --pdk sky130A
python3 tt/tt_tool.py --create-user-config --pdk sky130A
python3 tt/tt_tool.py --harden --pdk sky130A
python3 tt/tt_tool.py --create-tt-submission --pdk sky130A
```

The local hardening test used the support tools' merged configuration and
the official LibreLane 3.0.17 container with an already installed Sky130A
PDK at revision `8afc8346a57fe1ab7934ba5a6056ea8b43078e71`. It used the
6×2 DEF template, 100 ns clock, 54% placement density target, standard
Sky130 high-density cells and met4 routing ceiling. The density target is
a placement input and can differ from utilization after timing repair.
The template provides the pin locations and power connections.

For the quick independent area estimate, point `LIBERTY` at
`sky130_fd_sc_hd__tt_025C_1v80.lib` and run `make synth`. The Yosys mapping
uses a different ABC flow from LibreLane. In particular the quick estimate
does not account for the PDK cell exclusions, clock tree, route buffers,
power grid or fill. Use the physical reports for sizing.

For gate tests, return to the test virtual environment, set `PDK_ROOT`
to the directory containing sky130A and run the following from the project root.

```sh
cp runs/wokwi/final/pnl/tt_um_wasm1_sable.pnl.v test/gate_level_netlist.v
make equiv
make -C test GATES=yes
make gates
make companion-gates
```

To use a packaged power-pin netlist in place of the default, pass
`NETLIST=tt_submission/tt_um_wasm1_sable.v` to `make gates`. This replay
checks all 31,233 clocks including idle outputs, reset, stalls and the
ending trap. The simulation uses functional Sky130 models. Extracted
timing is checked separately by static timing analysis.
The additional `companion-gates` test connects the mapped iCE40
[backing store](../fpga/README.md) to the powered Sky130 netlist.

### External interface timing

With OpenSTA (`sta`) on PATH and `PDK_ROOT` set, run `make io-timing` after
hardening. It reads the final unpowered netlist, the constraints and the
three SPEF extractions. It crosses each extraction with the typical, slow
and fast SKY130 libraries. This separate report checks the shortest and
longest path for each of 11 used inputs and 14 changing outputs. It omits
unused inputs, constant outputs, and the clock itself. Find the path reports
and `summary.csv` in `build/io/`.

For an input, the script reports the required setup before the rising edge
and hold after the edge. It derives these by removing the assumed external
delay from the timing budget. For example, with the 100 ns period and 20 ns
external delay, setup is 80 ns minus setup slack, and hold is 20 ns minus
hold slack. These numbers include the constraint model for input drive,
clock uncertainty and timing derates. For outputs, the report shows the
earliest and latest data arrival relative to the launching clock at the
macro. Use the actual clock skew, mux and pad delays, board traces and
controller timing to close a physical system. Slowing the clock alone
does not repair a hold violation.

### Logic equivalence

`make equiv` uses Yosys, the SKY130 high-density Liberty models and ABC.
It compares a generic synthesis of the same RTL with the final unpowered
netlist. Override `UNPOWERED` to check another stage's `.nl.v`. Both sides
must retain the same state encoding. The script checks that all flops use
the project clock and pairs them by signal name and inferred ROM bit order.
Every register output becomes a common arbitrary input. ABC compares all
24 output bits and every next-state bit, including synchronous reset logic.
It must prove the proposed correspondence. A missing cell model, unmatched
register, counterexample or inconclusive comparison fails the test. See
`build/equiv/state-map.tsv` and `build/equiv/abc.log` for the mapping and
result. This checks logic after generic synthesis. It does not model
power, delay, analog behavior or unknown values.
