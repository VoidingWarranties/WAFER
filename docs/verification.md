# Verification and layout

See [physical implementation](implementation.md) for the Kôika layout,
timing margins and electrical checks.

## Proof and simulation

The [proof build](../formal/README.md) describes the dependency pins,
WasmCert corrections and assumptions. With the proof tools installed,
`make rocq-wafer` checks the [release theorem](../formal/release/theorem.md)
for arbitrary bounded inputs on the archived macro. Use
`make release-signoff` for its independent geometry and signoff checks.
Both use the verified files under `build/rocq/release`. The flow targets
that read `runs/wokwi` or `tt_submission` inspect a local hardening run,
which can be from a different revision.

The four processor monitors check [the generated core](../src/wafer.v).
The nine arithmetic monitors check [the numeric test module](../formal/rtl/numeric_test.v)
generated from the same Kôika rules. Together they contain 229 assertions.
Yosys exposes selected registers as outputs only in the proof harnesses.
The ASIC pinout stays unchanged. `make rocq-rtl` regenerates both modules
and compares them byte for byte with the checked-in files. The separate
[SMTCoq proof](../formal/theories/Routed.v) connects Kôika's circuit to
the powered implementation after reset.

The [instruction and error index](opcodes.md) maps each of the 172
recognized bytes and each of the 11 halt statuses to proof statements.
`make rocq-board` checks the [board samples](../board/README.md) against
the digital macro, including output enables, both wait states in the
final write of 42, four reset clocks and a deliberate trap.

### Historical comparison

`make compare-rtl` reads the four original Verilog files from Git commit
`5651a31679f816ec8b1ce410a7d3b9c7f44621e3` into a temporary directory.
It leaves the worktree and branch in place. In a shallow clone, fetch the
commit first with `git fetch origin 5651a31679f816ec8b1ce410a7d3b9c7f44621e3`.
The command compares all 623 next-state bits and 24 output and enable bits
at the cycle boundary. Swapping two next-state bits must yield a counterexample.

This diagnostic assumes matching registers and cycle schedules. A change
to either may require a new comparison. CI, the SAT tests and the release
proof work without this commit.

## Reproducing the tests

The local test toolchain used Linux x86-64, Python 3.13, cocotb 2.1.0,
Icarus 12, Verilator 5.032, Yosys 0.52,
GCC with C++20 and WABT 1.0.36. Install the simulator tools on PATH. For
the Python testbench use `python3 -m pip install -r test/requirements.txt`
in a virtual environment.

| Command | What it checks |
|---|---|
| `make lint` | Verilator warnings and Icarus elaboration of the complete design |
| `make standalone` | Combine the chip into one Verilog-2005 file, build a separate self-contained simulation, then run the factorial test |
| `make smoke` | Icarus and cocotb, public interface only, including randomized stalls, table growth during a host call and all ten nonzero halt codes |
| `make integration` | Host bindings, live table growth, board driver, start, LEB boundaries, 4 GiB memory edge, atomic trapping stores and extension rejection |
| `make limits` | Valid Wasm functions that fill each external stack exactly and then exceed it by one slot |
| `make differential` | 100 generated exports that share memory and a mutable global, compared with WABT's independent interpreter |
| `make numeric N=100000` | 12,477,612 numeric cases with bit-exact integer and IEEE references, including traps |
| `make testfloat` | Optional independent Berkeley TestFloat and SoftFloat oracle for 42 floating-point instructions |
| `make bitops` | Iterative result and progress invariants for all 16 shifts, rotations and bit counts |
| `make muldiv` | Arithmetic steps and traps of all ten serial integer multiply, divide and remainder operations |
| `make trunc` | Trapping float-to-integer conversions for both precisions and both integer widths |
| `make fp-setup` | Special values and initialization of the remaining floating-point arithmetic and conversion paths |
| `make integral` | Integer rounding of a float, with a floating-point result |
| `make fp-steps` | Local steps of addition, subtraction, multiplication, division and square root |
| `make rounding` | Common binary32 and binary64 normalization, subnormal handling, nearest-even rounding and packing |
| `make fast-numeric` | All bit patterns for 61 fixed-latency opcodes, plus early traps for the eight integer divide and remainder instructions |
| `make progress` | Proof that every numeric operation signals completion in at most 299 clocks after acceptance |
| `make transfer` | Header, address and payload sequence, byte order, read alignment and stalls |
| `make encoding` | Opcode space, block type, reserved bytes, float immediate sizes and LEB assembly |
| `make control` | Labels, branches, frame construction, local initialization and result unwinding |
| `make formal` | All numeric and controller checks plus Yosys SAT for pins, reset, stalls, faults, memory accesses and growth, table checks and numeric operand stability |
| `make mutations` | Run `make formal`, then require each of the 13 monitors to detect its injected fault |
| `make signoff` | Check routing, antenna, connectivity, Magic DRC, LVS, final constraints and all nine timing reports |
| `make layout-check` | Compare the delivery GDS, OASIS and LEF from the Tiny Tapeout package |
| `make stream-check` | Compare the independent Magic and KLayout GDS exports with one another and the LEF pin shapes |
| `make timed` | After routing, run the pin replay with cell and wire delays and check clock arrivals at every register |
| `make gate-spec` | Run the full WG 1.0 suite on the extracted gate logic, comparing all 24 output bits with the RTL on every clock |
| `make replay-hdl` | Icarus standalone, saved board vectors, every clock and the exact opcode set observed at the pins |
| `make replay` | Regenerate the trace using Verilator, check it against the saved board vectors and run the Icarus replay |
| `make companion` | Chip plus FPGA RTL, initial and mid-transfer resets, memory, indirect calls, faults and start functions |
| `make companion-synth` | iCE40 synthesis of the FPGA backing store and simulation with the chip RTL |
| `make companion-route` | Optional nextpnr-ice40 placement, routing and internal 10 MHz timing check for the FPGA backing store |
| `make demo-c CLANG=clang-19` | Freestanding C compiled with Clang and LLD 19, run on the RTL using both reference stores |
| `make sim && micropython test/micropython.py` | Optional MicroPython Unix port with ffi, demo board factorial and 31,233-clock pin check connected to Verilator |
| `make check` | Lint, shorter numeric run, integration, smoke, replay and differential tests |

### Exact stack bounds

Run `make limits` to check both hardware stack pointers through the
public pins. [The test](../test/limits.py) records the indices and sizes
of the stack transactions. It rejects reads above the highest initialized
slot or writes outside the stated capacity. The simulator inserts bus
stalls throughout.

- Two functions each allocate 32,767 zero-initialized locals. The innermost
  function reads the last local. The value stack reaches 65,535 entries
  and the caller returns 42. Keeping one extra constant live across the
  call causes status 9. The loader separately rejects 32,768 locals in
  a single function because the count would not fit in its descriptor.
- A recursive function uses `br_if` to return from its implicit function
  label. Each invocation adds exactly one frame. A countdown from 32,766
  fills all 32,767 control slots and returns 42. Starting at 32,767
  traps with status 9 while the value stack is still below capacity.

After `make gate-sim`, use
`PYTHONPATH=tools:board python3 test/limits.py --gates` to repeat these
checks with the post-route cell logic and compare the output pins on
every clock.

### Bus, decoding and control

The controller proofs start from arbitrary register contents.
For example, [the protocol check](../test/protocol.v) compares memory
bounds against a 34-bit end-exclusive address and verifies that an invalid
store traps before a bus request. It also checks out-of-range and null
table entries and signature mismatches. The proofs cover the specified
transitions. They do not prove the entire instruction set or termination.

- [transfer](../test/transfer.v) follows the address and payload one
  accepted beat at a time. Its reference reconstructs the received bytes
  in little-endian order, including when a short read needs padding.
  Stalls preserve the pending value, address, byte index and resume state.
- [encoding](../test/encoding.v) checks all 256 first bytes against an
  opcode bitmap. It checks the four value types and empty block type,
  zero reserved bytes and the four- and eight-byte float fetches. For
  LEB it tracks the low-order prefix after each new seven-bit group,
  checks the five- and ten-byte continuation limits and verifies that
  padding preserves the decoded value. The loader checks unused high bits,
  type safety and structural validity before execution.
- [control](../test/control.v) uses wider stack indices to check label
  and call records. This includes selection of the branch table default,
  preservation of the target loop label, restoration of caller context,
  the host mailbox path and value and control stack capacity checks.
  Records read back from the store are assumed to follow the
  [protocol](bus.md).

Run `make mutations` to check the proof harnesses. After the clean proofs
pass, [the negative controls](../test/mutations.py) override one register
update in a temporary copy of the corresponding generated module. For
example, one allows a four-byte load at 65,534 in a one-page memory.
Another changes the low bits of a square root remainder. Each run must
produce a SAT counterexample. An ambiguous register name, syntax error
or tool failure fails the test. The synthesis inputs remain unchanged.

### Numeric completion bound

The proof-only [monitor](../test/progress.v) assigns an integer bound on
the remaining clocks to each arithmetic state. Yosys exposes internal
wires during verification. The synthesis manifest stays unchanged.

For each opcode from 0x45 to 0xbf, the solver checks the initial step
from idle and an arbitrary step from any state satisfying the invariant.
The invariant bounds the iteration counter and requires a nonzero finite
significand for each operand undergoing normalization in UNPACK. The
highest set bit supplies a decreasing measure during shifts. The proof
checks that the bound starts at 299 or less, decreases on every busy
step, and ends with `done` asserted on returning to idle. An independent
case checks reset from any state. These one-step checks establish the
bound by induction, without unrolling 299 cycles.

The bound assumes the opcode remains stable and reset stays inactive
after the start edge. It includes arithmetic traps. It excludes fetch,
bus transfers, the CPU's result writeback and any delays in the host.
A Wasm loop can run indefinitely and a host can stall a transfer forever.
The proof is about completion. Numeric correctness is tested separately.

### Fixed-latency arithmetic

For the 61 one- and two-cycle instructions in
[fast_numeric.v](../test/fast_numeric.v), Yosys checks the result and
the exact completion cycle for every possible pair of 64-bit input
patterns. This covers integer and floating comparisons, integer addition,
subtraction, bitwise operations, integer narrowing and extension,
reinterpretations, floating abs, negation, minimum, maximum and copysign.
Floating comparisons use an independent sortable integer key with explicit
NaN and signed-zero rules. The same proof checks the early zero-divisor
and signed-overflow decisions on all eight division and remainder opcodes.
The iterative quotient and remainder results are outside that proof.

### Iterative integer operations

`make bitops` checks clz, ctz, popcnt, both shifts to the right, shl and
both rotations for i32 and i64. The [monitor](../test/bitops.v) computes
the answer for all remaining iterations from the current machine state.
For example, popcnt must return the number of set bits in the unprocessed
suffix plus the count already accumulated. For a rotate, the monitor
uses a pair of variable shifts over the whole word. The solver checks
initialization, preservation of that answer as the counter decreases,
delivery of the answer and the completion pulse.

`make muldiv` checks the two multiplies and eight division and remainder
opcodes. The [monitor](../test/muldiv.v) checks initialization, traps,
signs, magnitude preparation, an arbitrary iteration, writeback and
completion. The transition checks connect to the full operation by
the following arithmetic arguments. Here W is 32 or 64.

- In the multiplier, let a be the shifted multiplicand, b the remaining
  multiplier and c the accumulator. The solver verifies that b fits the
  remaining count and that one step adds a to c if b is odd, doubles a
  and halves b with truncation. The value c + a × b modulo 2^W therefore
  stays constant. It starts at the requested product. When b runs out
  of bits, c holds its low W bits.
- For division, the remainder starts at zero. After k input bits the
  solver requires it to be smaller than both the divisor d and 2^k. The
  next trial t doubles the remainder and adds the next numerator bit.
  Thus t fits in the word and is less than 2d. The solver checks a
  widened comparison of t against d, a single conditional subtraction
  and the bounds on the new remainder. Appending the comparison bit to
  the quotient preserves the identity that the consumed numerator prefix
  equals quotient × d plus remainder. Each step replaces one input bit
  with one quotient bit. After W steps the result is selected and the
  sign is applied, giving truncation toward zero for signed division.
  Signed remainder takes the numerator's sign. The minimum signed integer
  divided by −1 traps on division and returns zero on remainder.

These are local machine proofs with the algebraic induction shown above.
They do not require a second multiplier or divider in the chip.

### Floating-point arithmetic and conversion

Five further checks target the operations with variable latency. The
proof-only monitors use raw IEEE fields, wider intermediates and direct
rounding formulas. The design still uses the same serial datapath.

- [trunc](../test/trunc.v) checks all eight trapping float-to-integer
  conversions. The reference takes the integer part with a variable
  shift, then applies a magnitude limit for the destination type and
  sign. Each step preserves that result or its trap decision. For example,
  −0.75 truncates to zero even for an unsigned target. NaN and infinity
  trap before the loop.
- [fp-setup](../test/fp_setup.v) checks the other 28 instructions at
  entry. It checks exceptional values, signed zero, infinity, exact
  cancellation and canonical NaN, plus the choice of arithmetic path,
  signs, significands and exponents. For integer-to-float conversions it
  also checks the absolute value entering normalization, including the
  minimum signed input. Finite promotion and demotion enter normalization
  directly.
- [integral](../test/integral.v) checks all eight ceil, floor, trunc and
  nearest operations on their finite paths. Its reference separates the
  magnitude into whole units and an exact remainder. It checks the
  selected integer at each step and the sign of the result, including
  results with zero magnitude.
- [fp-steps](../test/fp_steps.v) checks the local arithmetic recurrences
  described below. It covers both precisions of add, sub, mul, div and sqrt.
- [rounding](../test/rounding.v) checks the common normalization,
  gradual underflow, round-to-nearest ties-to-even, packing and completion
  steps. The reference locates the highest set bit and computes the output
  unit size, with a lower bound for subnormals. It splits the scaled
  magnitude at the binary point and compares the fraction to one half.
  It adds the retained significand including its implicit bit to an
  exponent field one smaller than the target. This also handles a
  rounding carry from subnormal to normal or from finite to infinity.
  The invariant allows leading exponents from −3000 to +3000 and one
  extra exponent on a carry. Finite binary64 operands have leading
  exponents from −1074 to +1023.

For arithmetic, let the significand represent a value scaled by 2^62.
The checks on the serial datapath use these invariants.

| Operation | What a step checks |
|---|---|
| Add and subtract | Magnitude ordering, effective sign on subtraction, alignment by one with discarded nonzero bits retained in the low bit, and widened sum or nonnegative difference |
| Multiply | Add the multiplicand if the next multiplier bit is one. On each nonfinal step halve the accumulator and remember any discarded one. The accumulator stays below the multiplicand and the final sum fits in 64 bits |
| Divide | The current dividend is less than twice the divisor. A comparison gives the next quotient bit. At most one subtraction leaves a remainder smaller than the divisor. Double it for the next step. At completion any residual contributes to the low bit |
| Square root | For partial root q, remainder r and next pair p, compare 4r + p to 4q + 1. This is the difference between (2q + 1)² and (2q)². The new remainder stays between zero and twice the new root. The final nonzero remainder sets the sticky bit |

These properties check the transitions and their stated preconditions.
They do not constitute a single end-to-end formal proof of IEEE-754.
The independent differential tests below exercise complete instructions.

### Numeric differential testing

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
NaNs to WAFER's canonical arithmetic NaN and the invalid flag on truncating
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

The WG targets accept `WG_JOBS=4` to run up to four independent scripts
at once. The default is one worker. Each script gets its own registry,
imports and instances. Commands in the same script run in order and share
state. Each invocation starts with the same stall seed. Reports retain
the original file order, including when long scripts finish last.
Use `make boot-cert-gate-spec` for the receipt checker with gate simulation.
Select the pinned routed views as described in the
[release instructions](../targets/sky27a/rocq/README.md).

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
bytes produces status 8. The results describe local regression tests.

## Physical flow

The [SKY 27a workflow](../.github/workflows/sky27a.yaml) packages the
verified route by default. Select **Rebuild from RTL** on a manual run
for a fresh layout and a comparison with the packaged files. The
[IHP 27a target](../targets/ihp27a/) has its own flow and constraints.

Use a clean Git checkout with a commit and the Tiny Tapeout support tools
in `tt/`. The project is based on the Sky130 template for the
`ttsky27a` action. Check the template again if targeting a different shuttle.
The checked-in GitHub workflows use the official toolchain. Local steps
with Docker available are shown below. Run them in a fresh checkout, since
the hardening command replaces the previous wokwi run.

```sh
cp targets/sky27a/info.yaml info.yaml
cp targets/sky27a/src/{config.json,pnr.sdc,signoff.sdc} src/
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
3×4 DEF template, 100 ns clock, 46% placement density target, standard
Sky130 high-density cells and met4 routing ceiling. The density target is
a placement input and can differ from utilization after timing repair.
The template provides the pin locations and power connections.

For a repeat build with the same PDK already installed, the command
inside the LibreLane container is shown below. Run it in a fresh
checkout after generating `src/config_merged.json` with the support
tools. Mount `PDK_ROOT` at `/pdk`. Stage both SDC files beside the RTL as above.

```sh
mkdir -p runs/wokwi
librelane --manual-pdk --pdk-root /pdk --pdk sky130A --run-tag wokwi \
  --force-run-dir runs/wokwi --hide-progress-bar -j 2 src/config_merged.json
make signoff
```

For the quick independent area estimate, point `LIBERTY` at
`sky130_fd_sc_hd__tt_025C_1v80.lib` and run `make synth`. The Yosys mapping
uses a different ABC flow from LibreLane. In particular the quick estimate
does not account for the PDK cell exclusions, clock tree, route buffers,
power grid or fill. Use the physical reports for sizing.

For gate tests, return to the test virtual environment, set `PDK_ROOT`
to the directory containing sky130A and run the following from the project root.

```sh
cp runs/wokwi/final/pnl/tt_um_wasm1_wafer.pnl.v test/gate_level_netlist.v
make equiv
make -C test GATES=yes
make gates
make companion-gates
```

To use a packaged power-pin netlist in place of the default, pass
`NETLIST=tt_submission/tt_um_wasm1_wafer.v` to `make gates`. This replay
checks all 31,233 clocks including idle outputs, reset, stalls and the
ending trap. The simulation uses functional Sky130 models. Extracted
timing is checked separately by static timing analysis.
The additional `companion-gates` test connects the mapped iCE40
[backing store](../fpga/README.md) to the powered Sky130 netlist.

### Checking a new physical run

Run `make signoff` after hardening. The [checker](../targets/sky27a/verify/signoff.py)
requires three wire extractions with three libraries each. It checks the
reported input files for each corner, the clock period and electrical
limits, and the counts for slew, capacitance and fanout. It also checks
the timing slacks, Magic DRC, LVS, antenna, routing, critical connectivity
and filtered parasitic coverage metrics. This catches electrical warnings
even when the hardening tool exits successfully.

To check the saved reports without installing a PDK, extract the
verification archive and run
`python3 verification/test/signoff.py verification/layout` from the
parent directory. The archive keeps the opening section of each STA log
in `sta-inputs.log`. Use Tiny Tapeout precheck separately to check the
actual layout, footprint and pins.

### Comparing two builds

[The comparison script](../targets/sky27a/verify/rebuild.py) reads the delivered design,
routed geometry, timing constraints and parasitics from a LibreLane
`final` directory. After the first build, run
`python3 targets/sky27a/verify/rebuild.py > reference.json`. To check a second build,
give its output directory and the path to the saved manifest.

```sh
python3 targets/sky27a/verify/rebuild.py runs/wokwi/final --check reference.json
```

The verification archive includes `rebuild/original.json` from the
staged run and `rebuild/clean.json` from a separate, uninterrupted build.
The two manifests cover 18 files. The DEF, LEF, SDC and both netlists
are hashed as written. For the GDS the script clears the library and
structure timestamps. For the three SPEFs and nine SDFs it omits the
header date. Other bytes, including all labels, coordinates and timing
values, participate in the SHA-256 comparisons.

Changes to tool versions, routing choices or formatting can change the
digests. When a build differs, review the new files and repeat signoff,
gate tests and precheck for the actual layout being submitted.

### Full suite on the routed logic

For a longer functional check, run the complete WG suite again on
the post-route netlist. Set `CORE` to the test directory from
[the RTL test](#wg-10-core-suite) and `PDK_ROOT` to the directory
containing sky130A. From a checkout with the final layout, run

```sh
make gate-spec CORE=build/wg/test/core
cmp build/spec-report.json build/gate-spec-report.json
```

For the pinned route, run `make release-files` and pass
`UNPOWERED=build/rocq/release/layout/nl/tt_um_wasm1_wafer.nl.v`
to `make gate-spec`. Allow several hours on a single CPU.

The [equivalence tool](../targets/sky27a/verify/equiv.py) saves the functional
network before it cuts any flip-flops for ABC. This Yosys process
reads the signal netlist and nominal Liberty functions, with empty
models for unconnected fill and tap cells. The comparison requires a
unique named match for every register, then ABC checks every pair.
Verilator compiles the network as `Vwafer_cells` and the generated
RTL separately. The [driver](../test/pins.cpp) gives both models
the same inputs. The gate outputs drive each transaction, including
calls to imported functions. A mismatch in `uo_out`, `uio_out` or
`uio_oe` after any rising edge stops the invocation. This includes
reset, stalls, normal execution, halt and traps. The loader and WABT
perform the same validation and linking checks as in the RTL run.

This is a two-state, zero-delay check. The powered Icarus tests
check four-state behavior. The timing replay uses extracted delays.
For one program, build the comparison with `make gate-sim` and pass
`--gates` to `tools/run.py`.

### Pin replay with routed delays

With `PDK_ROOT` set, run `make timed` to replay the same diagnostic at
all nine extracted timing corners. It needs Python 3, Icarus Verilog
and the final `nl/` and `sdf/` directories. Set `VIEWS` to the directory
containing those two folders if they are elsewhere. For example, in a
source checkout next to the extracted verification directory use
`make timed VIEWS=../verification/layout`. Allow about 60 MiB of
temporary space. Results and the model for the last corner remain in
`build/delays/`.

[The script](../targets/sky27a/verify/sdf.py) translates the OpenSTA propagation delays to
a simulation model. It checks every SDF connection against the signal
netlist, puts point-to-point rise and fall delays on the wires and adds
parameterized Verilog `specify` paths to temporary copies of the PDK
functional cell models. Instances with no signal connections are omitted.
No generated model is used in synthesis or static timing analysis.

The translation uses the middle value of each delay triple within a
corner. Where OpenSTA gives multiple unconditional arcs for one input and
output, such as a multiplexer select pin, it uses the longest rise and
longest fall separately. Some cell models can have negative threshold-crossing
delays. If necessary, the script adjusts the time reference at
internal pins. Each edge u → v gains s(v) − s(u) on both transition times.
The shifts cancel along a path. All chip ports and register pins have
shift zero. The script fails if it cannot preserve those endpoints.
It reports how many parallel paths it combined and how many internal
time references changed. The release route required a single internal
adjustment in each of `nom_ff_n40C_1v95` and `max_ff_n40C_1v95`. The
other seven corners required none.

In addition to the pin comparison, the script independently sums the
clock-tree delays and the first clock-to-Q delay from the SDF. It checks
the first rising clock edge, falling edge and Q transition at **each of
619 registers** on the release layout against simulation at 1 ps resolution. This guards
against accidentally running the replay without delays.

This test models propagation on the exercised paths. Inertial pulse
filtering and multiple switching inputs can affect event simulation.
Icarus does not implement the library's setup and hold checks. Use the
separate post-route static timing results for those limits.

### Replay power estimate

Run `make power` with Icarus Verilog, `PDK_ROOT` and OpenSTA available
after hardening. This reruns the checked-in 31,233-clock sequence on
the powered functional cell models. Allow about 450 MiB of temporary
space for the simulation and `build/activity.vcd`. The power script reads the unpowered
netlist, SDC, nominal SPEF and typical Liberty file. It reports power
with default activity and with the measured toggles at 10 MHz.
The target requires every reported pin to have activity data. The VCD
includes the leaf cell pins because a trace of just the top-level nets
can leave the internal pin activities unannotated.

See `build/power.log` for the population counts and the internal,
switching and leakage components. These are average estimates for a
short diagnostic program. Functional simulation approximates glitches
and omits the distributed propagation delays. Pad, board and external
memory power are outside the model.

### External interface timing

With OpenSTA (`sta`) on PATH and `PDK_ROOT` set, run `make io-timing` after
hardening. It reads the final unpowered netlist, the constraints and the
three SPEF extractions. It crosses each extraction with the typical, slow
and fast SKY130 libraries. This separate report checks the shortest and
longest path for each of 11 used inputs and 14 changing outputs. It omits
unused inputs, constant outputs, and the clock itself. Find the path reports
and `summary.csv` in `build/io/`.

The same run writes `electrical.csv`. For each corner and each of
slew, capacitance and fanout it identifies the pin with the least margin,
its limit, the measured value and the slack. Units are ns, pF and load
count respectively. A weak cell can have the least capacitance margin
even if another cell drives a larger load. This independent report uses
the SDC exported by the flow. It may carry a stricter fanout goal from
placement. Use the post-route signoff reports for the counts against the
template's final limits.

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
the project clock and pairs them by signal name. The pinned release has
619 uniquely matched register bits.
Every register output becomes a common arbitrary input. ABC compares all
24 output bits and every next-state bit, including synchronous reset logic.
It must prove the proposed correspondence. A missing cell model, unmatched
register, counterexample or inconclusive comparison fails the test. See
`build/equiv/state-map.tsv` and `build/equiv/abc.log` for the mapping and
result. This checks logic after generic synthesis. It does not model
power, delay, analog behavior or unknown values.

## Checking the exported layout

The standard Tiny Tapeout workflow runs precheck on the hardened layout.
For the local run, the support tools' `precheck/precheck.py` script used
Sky130A with the precheck PDK revision listed in the
[implementation report](implementation.md#build-provenance). Keep the
GDS, LEF and powered Verilog files together with the same base name.
With the precheck dependencies on PATH, `PDK_ROOT` set to the precheck
installation, and the Python modules installed, run the following.

```sh
export PDK=sky130A
gds="$PWD/tt_submission/tt_um_wasm1_wafer.gds"
(cd tt/precheck && python3 precheck.py --gds "$gds" --tech sky130A)
make layout-check
```

The layout-check target works independently on the layout ZIP with the
KLayout Python package (`klayout==0.29.12`). It compares the top-level
name and dimensions against the LEF and checks the process tag and
database unit. It checks the XOR of all polygon regions on every layer
and the set of distinct label strings and positions. OASIS can combine
duplicate labels at the same position. The check counts those separately
and fails on any missing distinct label, extra label or nonempty XOR.
This stream comparison complements the design-rule and connectivity
checks on the GDS.

### Comparing the two layout exporters

The template turns off LibreLane's built-in KLayout XOR step.
`make stream-check` uses the same KLayout Python package to compare
the GDS files that Magic and KLayout generated independently. It checks
the 45 top-level port names, label centers, metal coverage of each
LEF pin and all polygon layers. KLayout can use one label for a supply
with several pins. Each supply rectangle must still be present.

The [comparison](../targets/sky27a/verify/streamout.py) checks the PDK's exclusion list
in `resolved.json`. It accepts just the top-level rectangular marker
that Magic draws on layer 81/14 (`areaid.lowTapDensity`). The installed
Sky130A technology file defines this marker under `layer LOWTAPDENSITY`
in `libs.tech/magic/sky130A.tech`. The checker rejects a change on any
other layer.

To repeat the comparison without a PDK, extract the layout and
verification archives into the same directory. With the KLayout Python
package installed, run the following there.

```sh
python3 verification/test/streamout.py verification/layout --submission tt_submission
```
