# Sable implementation and verification results

Sable executes all 172 WebAssembly Core 1.0 instructions on a Kôika
processor. The release uses the [3 × 4 SKY130 project macro](implementation.md).
The [candidate package](../formal/release/route.zip) contains the exact GDS,
powered netlist, pin abstract and signoff data. It has not been submitted
to a shuttle or tested on silicon.

![Metal routing of the checked Sable macro](wiring.png)

## What a run establishes

Start with candidate bytes, a catalog of imports, and a reset. The
processor runs a fixed Wasm evaluator that uses private external storage.
It validates, links and stages an instance. On rejection, the guest does
not run. On success, the controller installs the instance, launches the
start function if present, and permits calls to published exports.
A trapping start withholds publication. It can leave changes in shared
objects because instantiation already committed.

[`SableRelease.sable`](../formal/theories/SableRelease.v) binds all these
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
takes 470,822 clocks for the same preparation. It has per-run certificates.
Use the evaluator for the universal program proof.

## How the milestones fit together

| [Plan](plan.md) | Implementation and evidence | Scope |
|---|---|---|
| A · Toolchain | [Addition pilot](../formal/README.md#replaying-the-pilot), stalled transfers, mapped logic and a flipped output | Coq 8.18.0, WasmCert v1.0, Kôika, SMTCoq and pinned dependencies |
| B · Processor | [Hardware and schedule](../formal/rtl/Processor.v), [synthesis input](../src/sable.v), [reference comparison](../formal/scripts/rtl_compare.py) | 623 logical state bits and 24 output and enable bits. The reference RTL and SAT harnesses remain available. |
| C · Execution | [Opcode and fault map](opcodes.md), [instruction progress](../formal/theories/Execution.v), [observable prefixes](../formal/theories/Behavior.v) | Original instructions and immediate bytes, numeric results, traps and external effects. Exhaustion and service failures have separate outcomes. |
| D · Boot | [Compiler and firmware proof](../formal/compiler/README.md), [binary decoding](../formal/theories/Binary.v), [module validation](../formal/theories/Mvp.v), [installation](../formal/theories/Install.v) | The 308-byte [Wasm evaluator](../boot/eval.wasm) and [22,178-pair program](../boot/prepare.rom) implement the decision procedure. A private service supplies the tree and stack operations. |
| E · Integration | [Indexed storage and handoff](../formal/theories/SableProof.v), [guard circuit](../formal/guard/README.md), [linked clients](../formal/theories/HostedSystem.v) | Closed modules, an executable typed host, and existing stores under a matching catalog and service contract. Includes imported starts and re-exports. |
| F · Routed logic | [Checked resolution proof](../formal/gates/README.md) for the final powered netlist | 417,940 initial clauses. Reset establishes the correspondence between 619 physical flip-flops and the logical state. All finite input histories are covered after sampled reset. |
| G · Hierarchical LVS | [Checked connectivity](../formal/layout/README.md) on the exact GDS | 50,713 placed instances from 119 masters, 1,989,487 rectangles, 38,842 components. Covers both missing and unintended connections under the contact rules. |
| H · Cell behavior | [Extracted devices](../formal/devices/README.md) and [metal trace proof](../formal/layout/waveforms.md) | 130 master definitions including all used variants, 2,084 devices. Digital switch behavior depends on clock phases, settling and electrical assumptions. |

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
  are counted in that profile's processor simulation. Running the same
  three tests with three workers produced byte-identical reports to the
  single-worker runs, including per-script counts and opcode coverage.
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
  would take about 13.57 days at 10 MHz before stalls.
* **Shared stores.** Four [linked scripts](../formal/corpus/shared.md)
  exercise 270 commands with a persistent store. The earlier commands
  that set up each script overlap the snapshot counts. The executions
  include a trapping start with externally visible effects.
* **Sampled hardware.** The [board trace](opcodes.md) checks 31,233
  post-edge observations. It exercises all 172 opcodes, writes 42 into
  value slot zero and halts successfully. After four reset edges the
  next guest traps. A separate check inverts a result bit and requires
  rejection.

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
[locked PDK](../formal/release/README.md). From a clean checkout, run

```sh
make release-evidence
make release-signoff
make rocq-sable
```

The first command checks the [recorded evidence](../formal/release/evidence.md).
The second checks conventional signoff data. The third regenerates
certificates, compares the source artifacts, checks the assumption
reports and invokes `coqchk` on the top-level results. It does not require
the WG corpus. For the independent WG replays, see the
[receipt corpus](../formal/corpus/README.md), [evaluator run certificates](../formal/corpus/arena.md)
and [shared scripts](../formal/corpus/shared.md).
