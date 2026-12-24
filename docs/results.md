# WAFER implementation and verification results

WAFER executes all 172 WebAssembly Core 1.0 instructions on a Kôika
processor. The release uses the [3 × 4 SKY130 project macro](implementation.md).
The [SKY 27a target](../targets/sky27a/) contains the exact GDS,
powered netlist, pin abstract and [signoff data](../targets/sky27a/rocq/route.zip). The SKY130 template
supports this outline. [Shuttle space](implementation.md#template-and-shuttle-space)
remains unconfirmed. There has been no submission or silicon test.
The [integration guide](guide.pdf) summarizes the pin protocol, the two
loader paths, timing and verification in six pages.

![Metal routing of the checked WAFER macro](wiring.png)

## What a run establishes

Start with candidate bytes, a catalog of imports, and a reset. The
processor runs a fixed Wasm evaluator that uses private external storage.
It validates, links and stages an instance. On rejection, the guest does
not run. On success, the controller installs the instance, launches the
start function if present, and permits calls to published exports.
A trapping start withholds publication. It can leave changes in shared
objects because instantiation already committed.

[`WAFERRelease.wafer`](../formal/theories/WAFERRelease.v) binds all these
observations to one floor read from the release GDS.
The [statement guide](../formal/release/theorem.md) gives the precise
conditions on the storage, host service, input sizes, clock and environment.
The proof works from the digital interpretation of the pinned layout
through the gate netlist and Kôika schedule to a corrected WasmCert v1.0
model. A running program can loop forever. The proof accounts for finite
observations, including partially transmitted requests. Progress requires
the environment to service the interface.

For example, the 39-byte [addition module](../formal/pilot/add.wat)
computes `40 + 2`. Its proved boot cost is 1,429,500,402 active clocks
and the call takes 286. At 10 MHz that is about 143 seconds of boot
and 28.6 µs of execution before external delays. The [faster loader](../boot)
takes 470,822 active clocks for the same preparation. It has per-run
certificates. Use the evaluator for the universal program proof.

The [pin simulator](../test/pins.cpp) counts two reset edges and stops
when it observes HALT. The proof counts a final sample and excludes reset.
With no stalls, the simulator therefore reports one extra clock per
invocation. For example, it counts 470,823 clocks for the C loader and
287 for the call, or 471,110 clocks together.

## How the milestones fit together

| [Plan](plan.md) | Implementation and evidence | Scope |
|---|---|---|
| A · Toolchain | [Addition pilot](../formal/README.md#replaying-the-pilot), stalled transfers, mapped logic and a flipped output | Coq 8.18.0, WasmCert v1.0, Kôika, SMTCoq and pinned dependencies |
| B · Processor | [Hardware and schedule](../formal/rtl/Processor.v), [synthesis input](../src/wafer.v), [SAT checks](verification.md#proof-and-simulation) | 623 logical state bits and 24 output and enable bits. The 13 monitors check generated RTL directly. |
| C · Execution | [Opcode and fault map](opcodes.md), [instruction progress](../formal/theories/Execution.v), [observable prefixes](../formal/theories/Behavior.v) | Original instructions and immediate bytes, numeric results, traps and external effects. Exhaustion and service failures have separate outcomes. |
| D · Boot | [Compiler and firmware proof](../formal/compiler/README.md), [binary decoding](../formal/theories/Binary.v), [module validation](../formal/theories/Mvp.v), [installation](../formal/theories/Install.v) | The 308-byte [Wasm evaluator](../boot/eval.wasm) and [22,178-pair program](../boot/prepare.rom) implement the decision procedure. A private service supplies the tree and stack operations. |
| E · Integration | [Indexed storage and handoff](../formal/theories/WAFERProof.v), [guard circuit](../formal/guard/README.md), [linked clients](../formal/theories/HostedSystem.v) | Closed modules, an executable typed host, and existing stores under a matching catalog and service contract. Includes imported starts and re-exports. |
| F · Routed logic | [Checked resolution proof](../formal/gates/README.md) for the final powered netlist | 417,940 initial clauses. Reset establishes the correspondence between 619 physical flip-flops and the logical state. All finite input histories are covered after sampled reset. |
| G · Hierarchical LVS | [Checked connectivity](../formal/layout/README.md) on the exact GDS | 50,713 placed instances from 119 masters, 1,989,487 rectangles, 38,842 components. Covers both missing and unintended connections under the contact rules. |
| H · Cell behavior | [Extracted devices](../formal/devices/README.md) and [metal trace proof](../formal/layout/waveforms.md) | The 130 master definitions include all used variants. They contain 2,081 transistors, two resistors and one protection diode. Digital switch behavior depends on clock phases, settling and electrical assumptions. |

The [layout mutation tests](../formal/layout/faults.py) edit four copies
of the packaged stream. The assembly checker rejected a one-bit change
to a NAND cell polygon and a swap of the `ui_in[0]` and `ui_in[1]` labels.
The connectivity checker reported an open after one via was removed
and a short after a metal bridge was added.

## Reading the conformance counts

The WG 1.0 release at
[`977f970`](https://github.com/WebAssembly/spec/tree/977f97014c962f7bd1291fcc6d28b41a924882bf/test/core)
supplies 73 test scripts with 19,270 commands. The
[command index](../formal/corpus/coverage.json) partitions them and
marks the shared runs. WABT 1.0.36 produces 2,527 distinct preparation
attempts. There are also 430 text-only commands. Text parsing is outside
the binary core.

| Observation | Count | Interpretation |
|---|---:|---|
| Admitted modules | 782 | Includes instances with a start that can subsequently trap |
| Malformed | 661 | Rejected during binary decoding |
| Invalid | 989 | Failed the type and module rules |
| Unlinkable | 63 | Missing or incompatible bindings |
| Segment failures | 32 | Failed initialization bounds |
| Capacity refusals | 0 | The official preparation inputs fit the chosen profile |

Different experiments deliberately use different state lifetimes.

* **Full scripts.** The reference script runner preserves registrations,
  shared state, starts and calls. The guest phase takes 741,217,063
  clocks. Direct entry supplies prepared images. The receipt test adds
  3,277,935,135 processor clocks running the C loader. The evaluator
  profile accelerates preparation by simulating the storage operations.
  Its live catalogs require 33,717,776,885 operations. Only guest clocks
  are counted in that profile's processor simulation. The refreshed
  reports match the previous single-worker and three-worker results
  byte for byte, including per-script counts and opcode coverage.
* **Routed gates.** All three configurations also passed the full suite
  with the routed netlist driving the bus. The [pin driver](../test/pins.cpp)
  compared all 24 output and enable bits against the RTL on each
  rising edge. The three runs total 5,501,586,324 edges, including
  repeated guest executions. Each full report matches the corresponding
  RTL report byte for byte.
* **Extracted controller.** The [standalone service](../formal/station/README.md)
  ran 2,365 binaries and 16,181 actions with no failures. The run took
  3,344,831,925 clocks, including 66,414,683 stalls. This test skips
  252 commands involving imports, 10 registrations, 32 interactions
  with shared state and the 430 text-only commands. The WG runner and
  dedicated host and sharing tests cover the broader environment.
* **Frozen catalogs.** Each binary has a recorded snapshot of its
  environment. The [evaluator certificates](../formal/corpus/arena.md)
  cover 16,653,096,470 storage operations and 620,481,293 guest clocks.
  They account for 16,213 invocations, seven starts, 17 host callbacks,
  and 15 stops at a stack limit. The 11,723,780,526,414 boot clocks are
  calculated from checked path lengths. Replaying that many pin clocks
  would take about 13.57 days at 10 MHz before stalls. The extracted
  evaluator service independently matched the C++ model on the exact
  operation count and output words for all 2,527 inputs.
* **Shared stores.** Four [linked scripts](../formal/corpus/shared.md)
  exercise 270 commands with a persistent store. The earlier commands
  that set up each script overlap the snapshot counts. The executions
  include a trapping start with externally visible effects.
* **Board replay.** The [board trace](opcodes.md) checks 31,233
  post-edge observations. It exercises all 172 opcodes, writes 42 into
  value slot zero and halts successfully. After four reset edges the
  next guest traps. A separate check inverts a result bit and requires
  rejection.
* **Numeric checks.** The arithmetic unit passed 792,612 differential
  cases. The level 2 Berkeley TestFloat run covered 335,129,504
  vectors across 42 floating-point instructions, including conversions.
  See the [TestFloat setup](verification.md#berkeley-testfloat) for
  the independent reference implementation.

### Full evaluator boot at the pins

Three additional [gate simulations](../targets/sky27a/rocq/evidence.md#clocking-the-evaluator-at-the-gates)
ran the entire Wasm evaluator loop. The netlist drove the store on
every transaction. All 24 output and enable bits agreed with the RTL
on all 3,410,034,808 rising edges. These counts include reset overhead.

| Candidate | Storage operations | Loader clocks | Guest clocks | Observation |
|---|---:|---:|---:|---|
| [Addition](../formal/pilot/add.wat) | 2,030,540 | 1,429,500,403 | 287 | Returned 42 |
| [Forbidden byte in the proof fixture](../formal/theories/BootCases.v) | 1,338,809 | 942,521,779 | 0 | Malformed, no guest fetch |
| Type-correct with sign extension enabled | 1,474,449 | 1,038,012,339 | 0 | Malformed, no guest fetch |

The last binary contains `i32.const 0 i32.extend8_s drop`. WABT
1.0.36 accepted the bytes with its default settings. Disabling only
sign extension made it reject opcode `0xc0`. The two WAFER loaders
both rejected the module under the 2019 grammar.

## Evaluator cost

Different binaries stress different parts of the private store. These
are the three extremes in the [frozen measurements](../formal/corpus/tree.json).
For one preparation the active clock count is 242 plus 704 times the
number of storage operations. The times below assume 10 MHz with no stalls.
The stack and heap columns count entries in the evaluator's own storage.

| Binary | Storage operations | Collections | Peak stack | Peak heap | Active boot time |
|---|---:|---:|---:|---:|---:|
| `skip-stack-guard-page.0.wasm` | 4,375,744,103 | 5,613 | 37,189 | 393,216 | 85.57 h |
| `br_table.0.wasm` | 1,673,037,276 | 4,406 | 73,997 | 786,432 | 32.72 h |
| `names.2.wasm` | 1,395,015,788 | 19,765 | 15,105 | 131,072 | 27.28 h |

The first binary needs more than 32 bits for its operation count.
The branch-table test sets both space records. The names test triggers
the most collections. A device that provisions enough memory for these
cases can still spend days on a single boot.

## Design choices and limits

* The 65-bit shared adder stays. The extra bit retains carry and permits
  widened intermediate arithmetic. The existing fixed-width operations
  have proofs, including their latency and fault behavior. A narrower
  multiword datapath would require additional states and proofs of the
  intermediate results. The redesign preserves the external protocol.
* One guest invocation is active at a time. The [linked-script checks](../formal/corpus/shared.md)
  use an external coordinator with separate contexts for published
  modules and persistent shared objects. A host can route calls between
  instances. A module can have one table and one linear memory.
* A guest may use 65,535 live value slots and 32,767 control slots.
  Memory addresses cover up to 65,536 pages. The processor depends on
  external storage. Physical capacity depends on the implementation of
  that storage.
* The evaluator accepts up to 1 MiB each for candidate and catalog, uses a
  bounded arena and stages up to 65,536 rows. The [resource profile](../formal/compiler/README.md#limits-and-costs)
  states the other limits. Capacity failure is distinct from the
  language rejecting a candidate.
* The Kôika build uses 95,128.736 µm² of mapped cells, down 1.27% from
  the reference. Wire length increased by 3.77%. Nine corners met the
  10 MHz constraints. Worst setup was +68.6625 ns and worst hold was
  +0.0730 ns. Peak fanout reached its limit of ten. The same outline
  passed all 19 applicable Tiny Tapeout prechecks locally. A smaller
  floorplan would require its own route and proof.

## What still needs trust

1. The W3C recommendation and its formal interpretation. Review
   [the WasmCert changes](../formal/model/README.md), including the
   numerical corrections. The proof targets the revised model.
2. The proof kernel, computation primitives and
   [explicit assumptions](../formal/corpus/assumptions.txt). The
   combined inventory contains 49 entries, including primitive types,
   operations and their specifications, classical assumptions for
   reals and functional extensionality. The [physical proofs](../formal/layout/assumptions.txt)
   use a subset of 42. The SAT solver and geometry search tools propose
   evidence that the kernel checks.
3. The interpretation of the bytes that define the grammar, netlist,
   device models and GDS layer meanings, and their correspondence to
   the manufactured process. Physical contact, logic levels, clock
   ordering and settling have explicit models. Conventional timing,
   power, DRC and LVS results are separate evidence.
4. A conforming external service and host, clock, reset, immutable inputs,
   available storage and isolation. The logic proof of the firewall
   covers the specified controller circuit. Extracted executables also
   rely on code extraction, primitive implementations, compilation,
   runtime and I/O. The proof stops before a particular FPGA bitstream,
   physical RAM, shuttle harness, board wiring and fabrication.

## Reproducing the evidence

Use the [proof setup](../formal/README.md) and
[locked PDK](../targets/sky27a/rocq/README.md). From a clean checkout, run

```sh
make release-evidence
make release-signoff
make rocq-wafer
```

The first command checks the [recorded evidence](../targets/sky27a/rocq/evidence.md).
The second checks conventional signoff data. The third regenerates
certificates, compares the source artifacts, checks the assumption
reports and invokes `coqchk` on the top-level results. It does not require
the WG corpus. For the independent WG replays, see the
[receipt corpus](../formal/corpus/README.md), [evaluator run certificates](../formal/corpus/arena.md)
and [shared scripts](../formal/corpus/shared.md).

### Replay costs and coverage

The `wafer-sky27a-1` main proof completed in 38 min 30 s on a machine
with 32 vCPUs and 64 GiB of RAM that was also running other checks.
The parallel build used 2.69 CPU hours. The largest child reached
5.61 GiB of resident memory. The measurement includes building the
pinned dependencies from source and replaying the main proof.
Concurrent jobs can need substantially more memory.

The WG builds ran on the same machine. Their 914 timed proof commands
used a combined 26.64 CPU hours across concurrent jobs. This excludes
imports, work outside those commands, linking and the independent
kernel replay. See `results/resources.txt` in the
[archive](../targets/sky27a/rocq/evidence.md#inspect-individual-logs)
for the measurements by module.

| Replay | Required declarations | Assumption reports |
|---|---:|---:|
| Main proof, board and clients | 44 | 493 |
| Addition certificate | 6 | 6 |
| WG preparation receipts, calls and host transcripts | 48 | 48 |
| WG evaluator costs and sessions | 49 | 86 |
| Shared scripts | 1 | 44 |

The [SKY 27a index](../targets/sky27a/rocq/evidence.json) binds 920
inputs to [60 logs and reports](../targets/sky27a/rocq/evidence.md).
The checker requires 148 declaration checks across the five proof
families and 677 assumption reports. Three declarations occur in both
the main proof and the evaluator replay, giving 145 distinct required names.
The kernel also checks their dependencies.
