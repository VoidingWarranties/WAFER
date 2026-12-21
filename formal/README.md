# WAFER proof build

The [implementation plan](../docs/plan.md) defines the target and its
acceptance criteria. Development outputs live under `build/rocq`.
The [Kôika source](rtl/) generates both RTL modules.

## Which theorem to replay

* [`WAFERRelease.wafer`](theories/WAFERRelease.v) is the top-level result.
  `make rocq-wafer` uses the pinned GDS and a single recursive kernel replay
  for the physical and functional proofs. [The statement and its premises](release/theorem.md)
  cover both clients. [`PanelExamples.transactions`](theories/PanelExamples.v)
  exhibits physical runs with exact input bytes and observations.
* [`HostedSystem.wafer`](theories/HostedSystem.v) extends that result to a
  monitored mailbox with imported starts and re-exported hosts.
  [`HostedScope.any`](theories/HostedScope.v) includes pending requests
  at arbitrary pulses. Run `make rocq-mailbox` to check these separately.
  [`HostedDemo.callbacks`](theories/HostedDemo.v) gives a concrete witness.
* [`RelayExamples.routed`](theories/RelayExamples.v) gives continuous
  physical runs of four [linked scripts](corpus/shared.md), including
  the trapping start in `linking.wast`. Use `make rocq-relay CORE=...`.
  The external service keeps a separate guard context per published guest.
* [`WAFERProof.wafer`](theories/WAFERProof.v) joins the digital macro,
  evaluator, indexed storage, external firewall and a typed host.
  Use `make rocq-tree` after installing the toolchain below and the
  [physical prerequisites](release/README.md). Read the
  [boot compiler guide](compiler/README.md) for the exact program,
  limits, clock counts and tests.
  Its [general client clause](theories/TreeEnvironment.v) also permits
  existing objects supplied by an embedding under explicit contracts.
* [`TreeProfile.classify`](theories/TreeProfile.v) separates success of
  the evaluator itself from the candidate verdict. An exhausted private
  bank raises the service fault. [`TreeStage.decision`](theories/TreeStage.v)
  distinguishes the guest, its rejection phase, a bad catalog and a full
  destination. Start traps and subsequent calls appear in the guest trace.
* [`TreeDock.grant`](theories/TreeDock.v) connects the indexed controller
  used by `wafer-tree` to the same guarded handoff. The [C boot path](../boot)
  has [per-run checks](corpus/README.md) and a [separate extracted service](station/README.md).
  The two paths use distinct fixed images and [firewalls](guard/README.md).
* `make rocq-release` checks a short example against the same
  [routed artifacts](release/README.md). The [pin-level equivalence](gates/README.md)
  applies to arbitrary post-reset traces. The [physical proof](layout/README.md)
  and [device contracts](devices/README.md) use a digital abstraction of
  SKY130 and assume electrical and timing conditions.

The switch export and proof audit cover several distinct theorem families.
Use the matching assumptions file for each. See the
[corpus list](corpus/assumptions.txt) for the integrated results. Kernel
checking does not verify OCaml extraction, a simulator, physical RAM or an
arbitrary board controller.

## Replaying the pilot

Use opam 2.4.1, GNU Make 4.3 or later, Git, a C toolchain with Clang, GMP,
WABT, Python 3 and Yosys 0.52 (fee39a3284c90249e1d9684cf6944ffbbcbb8f90).
The extra independent simulation uses Icarus and the open_pdks SKY130A
HD functional Verilog models. From the root of the checkout, in a fresh
switch, run

```sh
opam switch create wafer --empty
opam repository add --switch=wafer rocq-released https://rocq-prover.org/opam/released
opam switch import --switch=wafer formal/wafer.export
eval "$(opam env --switch=wafer --set-switch)"
export LIBERTY="$PDK_ROOT/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib"
make -f formal/Makefile libraries
make rocq-pilot
make rocq-audit
```

Set `PDK_ROOT` to the directory containing `sky130A` before running these
commands. The switch export contains all 31 package versions and their
opam metadata, including OCaml 4.14.2, Coq 8.18.0, MathComp 1.18.0,
CompCert 3.14, Flocq 4.1.4 and SMTCoq 2.2+8.18. Rebuilding the dependencies
uses the upstream licenses. The proof build does not redistribute their
executables. The two source trees are shallow pinned Git checkouts.
`scripts/dependencies.sh` checks the revisions and exact diff. The compatibility patch for
WasmCert v1.0 handles the singleton `testop` constructor explicitly in
the transparent equality proof. It retains the original statement,
language datatypes, reductions and instantiation relation. The
[induction patch](patches/wasm-induction.patch) keeps the proof of
instantiation determinacy independent of the Eqdep axiom. A separate
[semantic patch](patches/wasm-mvp.patch) fixes numeric operations and
packed loads. Read the [model review](model/README.md) before using the
results. Only the upstream reproducer uses the compatibility patch alone.

## Evidence for milestone A

* `WasmPilot.v` binds the bytes emitted by `wat2wasm` to a reviewed
  39-byte encoding. For the corresponding hand-written syntax tree it
  proves WasmCert's relational instantiation via the proved executable
  instantiator. It proves lookup of `add` and the complete small-step
  invocation, through the local frame and label, to the i32 result 42.
  The pairing of this single binary encoding with this syntax tree is
  reviewed manually. This is the pilot's initial image boundary.
* `Slice.v` uses an actual Kôika rule, schedule, compiler and
  `compiler_correct`. `Gates.v` checks the **entire emitted file** against a
  restricted two-cell serializer, including instance and port order.
  A different mapping or Yosys header requires review. The digital
  functions of XOR3, XNOR3 and MAJ3 are explicit library contracts.
* `Miter.v` turns disagreement between two three-input cones into a
  propositional formula. A disagreement implies a satisfying assignment.
  SMTCoq's resolution checker validates an eight-step refutation for the
  real mapping. The formula is constructed inside Coq, including both
  output bits. This small truth-table encoding costs exponentially many
  rows and is confined to small cones.
* `Ripple.v` composes the bit result by induction over any width. It
  proves the carry/no-borrow convention. `Wire.v` proves the exact
  accepted prefix and remaining suffix for every finite READY trace.
  `Pilot.pilot` ties invocation and the low 32 bits of the ripple result to
  the 13 accepted bytes of a result write to slot zero. An unbounded
  wait may prevent completion. This boundary abstracts away the CPU
  control, operand fetch, faults and reset.
* `Pilot.counterexample` replaces the observed low slice with an XNOR,
  proves rejection and exhibits the wrong result 43. The separate
  Icarus check exercises the mapped cells with 4,096 input pairs and
  that witness against foundry simulation models.

`make rocq-audit` compares the union of three transitive assumption
reports with [the reviewed list](pilot/assumptions.txt) and rechecks
`WAFER.Pilot` with `coqchk`. The first replay took about 90 seconds for
the latter check. The list comprises primitive 63-bit integer operations
and specifications, dependent functional extensionality, classical
excluded middle and the two classical real-number decision principles.
No host-application axiom, Kôika magic axiom or project admission appears
in the pilot report. The kernel, the identified principles, the fidelity
of the imported model and the quotation of local files remain trusted.
The [reference stream check](physical/README.md) is separate evidence.

## Kôika processor

Run `make rocq-rtl` in the same switch. It builds the scheduled processor,
extracts its compiled circuit, checks both shipped Verilog files against
regeneration, runs strict lint and repeats the compiler proof audit. To
update the checked-in RTL after editing the Kôika source, run
`make rocq-update`, inspect the diff and rerun verification. The
Tiny Tapeout manifest consumes only `src/wafer.v`.

* [Hardware.v](rtl/Hardware.v) builds **typed Kôika actions** with explicit
  widths. Guarded patches describe simultaneous pre-edge reads and
  last-assignment priority. Each field has one write to port 0.
* [States.v](rtl/States.v) separates instruction phases, arithmetic states
  and store tags. [Transfer.v](rtl/Transfer.v), [Decoder.v](rtl/Decoder.v)
  and [Control.v](rtl/Control.v) own bus sequencing, operand fetch,
  bounds, labels and frames. The machine has 53 instruction phases.
* [Integer.v](rtl/Integer.v), [Floating.v](rtl/Floating.v) and
  [Numeric.v](rtl/Numeric.v) implement the 24 arithmetic states. They
  retain the shared 65-bit add/subtract path, three 64-bit temporaries,
  explicit sticky bits and signed 13-bit exponents.
* [Processor.v](rtl/Processor.v) schedules the pre-edge pin observation,
  then one atomic controller and arithmetic update. The controllers read
  one another's old state. The only external functions read input pins.
  The three observation fields expose combinational D values and never
  feed the next state. The printer rejects observation feedback.
* `Processor.trace_compilation` specializes the verified Kôika compiler
  to these rules and constant optimizations and composes it by induction.
  It covers every register and observation at every edge for arbitrary
  finite input streams and starting banks. `Engine.exhaustive` proves the
  transition table covers each phase once. These results and the 623-bit
  source state count are closed under the global context. They cover the
  formal circuit. The OCaml extraction, [printer](rtl/emit.ml), and
  synthesis still require independent translation validation.
* The [extraction](rtl/Extract.v) overrides Kôika's default OCaml integer
  representation for N, Z and positive with Zarith. A native OCaml
  machine integer cannot represent the 64-bit constants. The numeric
  test module is a separate view of the same extracted register logic.

The following targets keep generated files and reports under
`build/rocq`. Set `CORE` to the WG 1.0 test directory and
`TESTFLOAT_GEN` to the Berkeley generator.

```sh
make -f formal/Makefile numeric testfloat integration differential limits spec
```

`make formal` and `make mutations` check the two generated files directly.
For an optional [historical comparison](../docs/verification.md#historical-comparison),
use `make compare-rtl` on the checked-in processor or
`make -f formal/Makefile rtl-equiv` on a freshly emitted processor.
The comparison cuts both designs at all 623 state bits before
recoding. It checks a bijection, a common rising edge, all 24 pins and
all D inputs for arbitrary states and inputs using Yosys and ABC.
Each X introduced by the reference task multiplexers gets an independent
input. Swapping two D outputs must fail. This is an additional diagnostic
outside the Coq kernel.

The first generated build passed 792,612 numeric comparisons, 1,316,640
Berkeley TestFloat inputs, nine integration tests, 100 stateful exports,
the stack limits and 19,270 WG commands over 741,217,063 clocks. The
73-file WG report matched the reference byte for byte and included all
172 opcodes. These tests use the original loader and store.

## Frozen C boot image

The [boot guide](../boot/README.md) gives the ABI and regression commands.
`make rocq-boot` builds the literal byte and descriptor inputs, checks
four assumption reports and runs `coqchk` on `WAFER.BootInstance`.

* [Reader.v](theories/Reader.v) proves that successful bounded LEB
  reads consume an input prefix, consume at least one and at most
  ceiling(width/7) bytes and satisfy the requested mathematical range.
* [BootDecode.v](theories/BootDecode.v) decodes exactly the permitted
  bootstrap shapes to WasmCert syntax. It checks section and body sizes,
  complete consumption, instruction immediates and nested block boundaries.
* [BootImage.v](theories/BootImage.v) recomputes the type list, function
  entries, locals, block records, globals, address exports, limits and data
  from the literal ROM. The checked equality and WasmCert's sound type
  checker establish `BootImage.frozen_rom`.
* [BootInstance.v](theories/BootInstance.v) uses the WasmCert instantiation
  theorem for the empty host. It proves successful installation with no
  imports or start, then resolves `prepare` to invocation of function 0
  with the same store and the new instance. The four transitive assumptions
  are listed in [boot-assumptions.txt](boot-assumptions.txt).

This proof covers preparation **of the loader**. Its effect on an arbitrary
guest is outside this theorem. The restricted integer ROM decoder is
independent of the guest validator. The file embedding and its digest
check remain external.

## Reference circuit at the clock boundary

Run `make rocq-reference` after building the pinned libraries. This target
does not invoke an RTL frontend, Yosys or a solver. It regenerates the
candidate Boolean DAG, proves both directions of its interpretation,
reviews the assumptions and replays the proof objects using `coqchk`
with its bytecode compiler enabled.

* `Combinational.compiled` relates each compiled Kôika result to the
  corresponding combinational action by reasoning about port 0 reads,
  simultaneous writes, the two-rule scheduler and compiler correctness.
* `Blast` proves the word operations, including arithmetic and signed
  comparisons, for symbolic bits in any suitable Boolean algebra.
  `Symbolic.coverage` checks the actual processor uses only this fragment.
  `Symbolic.circuit` applies the interpreter to the complete processor.
* `Pins` assigns 18 variable input pins and 623 state positions. The
  candidate cut retains 619 independent state bits. In the seven-bit
  LEB return field, positions 2, 4 and 5 read bits 0, 3 and 1 respectively.
  Bit 6 reads zero. This restricts the compared starting state. Preservation
  and reset are separate obligations of the implementation comparison.
* `Aig` verifies shared AND nodes, using SMTCoq literals and low-bit
  inversion. Missing or misindexed nodes cannot establish a match.
  `Reference.internal_circuit` checks the 647 results, ordered by the
  register enumeration and then by ascending bit index. The last 24
  positions are the three output buses. `Reference.covers_all_inputs`
  constructs a satisfying assignment for every cut input, including both
  values of reset and enable.

The candidate producer uses OCaml extraction and Python packing. The
proof checks every result again inside Rocq. Its additional assumptions
are the reviewed integer and array primitives and their specifications
in [the manifest](gates/reference-axioms.txt).

## From clocks to execution

* `make rocq-clock` checks [Clock](theories/Clock.v),
  [Cycle](theories/Cycle.v), [PhysicalState](theories/PhysicalState.v)
  and the pin protocol. The `N`-valued interpreter retains the original
  Kôika action in each expression. [The mirroring script](scripts/mirror.py)
  is an untrusted proof aid. Erasure must be definitionally equal to the
  processor. The proof relates each register update to the scheduled rules
  and the compiled circuit. The projected state omits observation wires
  that are driven afresh every cycle.
* [Peripheral](theories/Peripheral.v) uses the external pins alone. Reads
  snapshot on the first payload byte, writes commit on the last.
  [Closed](theories/Closed.v) proves that a successful finite run determines
  every completed conversation, including exact transactions and terminal
  state. It constructs a conversation for every schedule of finite waits.
  A peer can still withhold ready forever. The fuel counts unstalled
  clocks, including the sample of the final status.
* [Snapshot](theories/Snapshot.v) supplies a sparse closed-world memory
  for examples. [Addresses](theories/Addresses.v) checks the actual
  access state against an unbounded end address, including the case
  where the second 33-bit addition wraps, and proves the overflow and
  success paths for growth.
* `make rocq-add PNL=...` additionally replays
  [MacroAdd.round_trip](theories/MacroAdd.v). It binds the same powered
  gates to the pins, for any power-up state followed by reset. The test
  reads a 39-byte Wasm module with its first opcode at byte 33.
  [SampleImage](theories/SampleImage.v) checks decoding, WasmCert typing,
  instantiation, export lookup and reduction. [FullAdd](theories/FullAdd.v)
  proves the exact 18 events, 286 clocks and returned bits of this example.
  The script and well-formed snapshot are specific to this guest. General
  instruction refinement and the behavior of the loader on arbitrary
  candidates are separate obligations.

## Local Wasm instruction theorems

`make rocq-memory` checks 17 statements about loads, stores and pages.
[Linear](theories/Linear.v) relates every byte of the sparse store to
WasmCert linear memory. It requires zero initialization, agreement beyond
the current extent and a matching maximum. [Payload](theories/Payload.v)
and [LoadWord](theories/LoadWord.v) derive signed and unsigned results from
the Kôika shifts and concatenations, preserving floating-point payloads.
[MemoryStep](theories/MemoryStep.v) gives the actual WasmCert reductions.
The host, frame, memory address, contents, static offset and alignment are
parameters. These results start at the access, load, reserved-byte or
growth state. They require the right operands and current instance.
They establish the next request, result and trap cases at those boundaries.
They do not alone prove that every fetch, intervening bus cycle and
continuation reaches those states.

## Instruction boundaries and the physical bus

`make rocq-packet` checks complete transfers, including failed commands.
[Path](theories/Path.v) counts accepted or internal clocks. Each edge
checks the concrete pin response, link state, event list, and full
projected Kôika state. [Packet](theories/Packet.v) reconstructs a command
from the header and four address beats. [ReadPacket](theories/ReadPacket.v)
takes a single snapshot and reconstructs the low bytes after eight shift
clocks, including padding. [WritePacket](theories/WritePacket.v) proves
that every proper prefix leaves the store unchanged. The last byte issues
the only change. A rejected transaction halts with status 10.

`make rocq-leb` checks instruction fetch and every LEB accepted by
[Reader](theories/Reader.v). The cursor denotes a suffix of the original
binary and the link sees one transaction per byte. [LebRun.decode](theories/LebRun.v)
proves both the decoded value and the resumption PC, including signed
values, all valid lengths, redundant padding and the special branch-table
index path. It takes 14 clocks per encoded byte plus 11 from the LEB state.

`make rocq-memory-run` checks the complete transactions after the access
decision and both page operations. `make rocq-instruction` additionally
checks the full decoder whitelist, both immediates, operand reads and
instruction-boundary theorems [MemoryInstruction.load and store](theories/MemoryInstruction.v)
for all 14 loads and 9 stores. [Retire.at_pc](theories/Retire.v) connects
a cursor, an operand suffix, its height, and a live physical fetch state.
The conclusion pairs a WasmCert reduction with the actual pin trace and
either an updated boundary or a trap. The frame, lower slots and linear
memory relation are preserved. A trap leaves the input snapshot intact.

Given a valid encoding with a total of *k* bytes of alignment and offset,
the following are exact no-stall costs from fetch to fetch or entry into
the halted state. They exclude the terminal status sample.

| Instruction | Success | Bounds trap |
|---|---:|---:|
| Load | 14k + 80 | 14k + 53 |
| Store of *n* bytes | 14k + 72 + n | 14k + 67 |

`make rocq-pages` checks both page instructions from fetch. A literal
reserved zero byte is required. With available stack space, size takes
42 clocks. Growth takes 66 on success and 56 on refusal, including the
amount read and the result writeback. The successful path preserves all
existing bytes, exposes only zeros and updates the page count in both
the snapshot and the machine.

These theorems are universal over the indicated operands, code bytes,
host, frame and represented memory in the closed snapshot profile.
The store represents a single active linear memory. Theorems about
multiple linked instances need a relation for shared storage. The
preconditions include a live frame, valid stack height and an intact
byte cursor. The instruction lemmas alone do not establish that every
boot or guest program maintains all of these conditions.

## Following one instruction

The proofs use the original byte PC. A successful instruction establishes
`Retire.at_pc` for the next instruction. The stack relation lists the top
value first. `Retire.path` witnesses a chain of actual clock ticks with
the responder idle at both ends. `Path.completes` appends a checked suffix
to such a prefix. `Unwind.reported` turns a trap path into a completed
pin conversation. An unbounded wait may prevent the next transfer.

For arithmetic, [NumericInstruction.lift](theories/NumericInstruction.v)
requires both an operational WasmCert reduction and a bounded calculation
from the issued operands. Its conclusion covers opcode fetch, one or two
pops, arithmetic, result writeback or fault, preservation of lower slots
and the next PC. The bounds count 29 clocks before issue for a unary
operation, 43 for a binary operation, and up to 14 after calculation.
The arithmetic proofs use the same 65-bit two's complement adder in
[Carry.v](theories/Carry.v), including its no-borrow output.

Each target below checks the indicated `Print Assumptions` reports and
runs an independent `coqchk` replay. In each family, the theorem names
are listed in the corresponding `*Audit.v` file.

| Make target | Scope |
|---|---|
| `rocq-numeric-path` | Issue, frozen operands, internal steps, progress, writeback and faults |
| `rocq-direct` | Bitwise operations, eqz, wrap, both extensions, four bit-exact reinterprets |
| `rocq-comparison` | Wraparound add and subtract, all 20 integer relations |
| `rocq-mul-div` | Multiplication, division and remainder in both widths, including zero divisor and signed overflow |
| `rocq-shift-count` | Rotations, shifts with masked counts, clz, ctz and popcnt |
| `rocq-float-fast` | Exact binary32 and binary64 fields, abs, neg, copysign, comparisons, min and max |
| `rocq-trunc` | Eight float-to-integer conversions, 13-bit exponent operations, signed minimum and out-of-range traps |
| `rocq-round` | Comparison-preserving sticky shifts, normalization, nearest-even rounding against Flocq and final encoding |
| `rocq-float-convert` | Eight signed and unsigned integer-to-float instructions, promotion and demotion |
| `rocq-integral` | The eight integral rounding instructions, their signed zero rules and tie handling |
| `rocq-float-products` | Multiplication and division in both widths, including 63-digit recurrences and all special cases |
| `rocq-root` | Both square roots, including the 61-step radix-four input recurrence and rounding |
| `rocq-float-add` | Floating-point addition and subtraction through retirement, including exact cancellation and sticky-bit preservation |
| `rocq-arithmetic` | Exact coverage from 0x45 through 0xbf, WasmCert typing and a 314-clock bound from fetch for every numeric instruction |
| `rocq-progress` | Binary grammar, WasmCert typing inversion, live object invariants and a common progress theorem for 161 non-control instructions |
| `rocq-activation` | Progress for every opcode and delimiter under nested typed labels, including table dispatch and direct and indirect call arguments |
| `rocq-execution` | Arbitrary call depth, descriptor resolution, activation entry, return, and witnessed frame or value exhaustion, starting from reset |
| `rocq-behavior` | Whole-program WasmCert refinement and productive execution from arbitrary power-up and reset, including every finite stalled prefix |
| `rocq-endpoint` | Pinned GDS, library and powered netlist with the general closed and host-service execution theorems |
| `rocq-binary` | Full-consumption module grammar, UTF-8, LEB, two-way instruction decoding and unique source block indices including the exact boot ROM |
| `rocq-install` | Executable reference installer with two-way validation, named linking, atomic failure and exact WasmCert instantiation |
| `rocq-deploy` | Check instantiation through reset, object addresses, blocks and signatures, including launch of the exact boot ROM for arbitrary bounded inputs |
| `rocq-source` | Tie the boot and guest entry proofs to the exact powered netlist, routed GDS and cell results |
| `rocq-receipt` | Check loader decisions and every staged word against the abstract installer, and [run the monitor](checker/README.md) |
| `rocq-handover` | Prove isolation through partial requests, restricted-port replay, rollback and handoff from the boot macro to every admitted guest |
| `rocq-system` | Combine a checked boot receipt with start, trap and repeated stateful exports on the exact powered macro |
| `rocq-serializer` | Prove the register-level record adapter, completion under service, denied accesses and the guarded boot-to-guest session |
| `rocq-fpga` | [Check the exact AIGER guard](guard/README.md) through reset, publication, faults and repeated routed-ASIC invocations |
| `rocq-producer` | Execute the shipped boot bytes in Rocq and prove exact results for named cases and arbitrary 16-byte custom and data payloads |
| `rocq-continuous` | Carry gate and guard latch state through loading, start, traps, and successive mutable-global calls with WasmCert reductions |
| `rocq-watchdog` | Classify every bounded boot window, including seal loss mid-packet, and prove two-sided cycle thresholds |
| `rocq-station` | [Extracted controller](station/README.md), sparse memory, exact tagged service and stateful WasmCert results |
| `rocq-variables` | Constants, unreachable, nop, drop, select, local and global operations, stack slots and object packets |
| `rocq-labels` | Block, loop and if/else records, end, explicit returns, direct, conditional and table branches |
| `rocq-calls` | Cold entry, direct and indirect calls, native invocation, local clearing, frame restoration and final result delivery |
| `rocq-host-service` | Lifting closed transactions to an extended port, call and reply packets, reloading page limits, host success and refusal |
| `rocq-host-sessions` | Typed stateful callbacks and guarded multi-call sessions. `rocq-host` runs both host audits. |
| `rocq-tree` | Exact evaluator and ROM, universal boot, finite indexed storage, external firewall, host contracts and pinned digital macro. Includes the [concrete examples](theories/TreeExamples.v). |
| `rocq-board` | [Pin-by-pin board replay](../docs/opcodes.md), 172 fetched opcodes, halt codes and final value write |
| `rocq-tree-attest` | [User module](corpus/arena.md), exact active clocks, guarded admission or refusal and calls on the same physical macro |
| `rocq-profiles` | [Indexed storage and execution](corpus/arena.md) with independent WG import snapshots |
| `rocq-relay` | [Persistent shared objects](corpus/shared.md), starts, registrations and cross-instance effects |

[FloatWord.v](theories/FloatWord.v) proves the raw encoding directly
from Flocq. In a finite nonzero number with mantissa *m* and exponent
*e*, the magnitude field is `(e − emin) × 2^mw + m`, where *mw* is 23
or 52. This also holds for subnormals. [FloatOrder.v](theories/FloatOrder.v)
proves the magnitude comparison against `Binary.Bcompare`. The signed
zero rules and the unordered case are handled separately. Sign operations
retain all payload bits, including those of signaling NaNs.

### Control and external services

[Launch.main](theories/Launch.v) starts from the cleared machine. It
reads the two boot words, looks up the descriptor, pushes a return record,
initializes local slots and establishes the first fetch. The initial
arguments are preloaded in ascending addresses. A nested call uses the
live operand suffix, with the last argument nearest the top.
[ClearLocals.run](theories/ClearLocals.v) covers partial allocation
before stack exhaustion. A return restores BP and CP from the live
function frame even when intervening labels remain on the control stack.
A result is copied using the **old** top pointer.

The control lemmas separate byte decoding and record manipulation from
WasmCert's administrative reductions. They assume the supplied block
map, descriptors, continuation addresses and signature dictionary match
the instance. The indirect-call proof includes a bad index, a null entry
and a type mismatch. A duplicate-free dictionary of full signatures
permits duplicate module type entries to share an ID. The caller must
maintain this invariant when an imported table changes.

[HostService.invoke](theories/HostService.v) is conditional on the
explicit `service` contract. A successful callback must implement
WasmCert's `host_application` for the selected instance and arguments,
preserve private slots, return a represented store and supply updated
page limits. The callback runs on final accepted write. Its result read
cannot rerun the callback. A refusal yields status 10 and the storage
state from before the refused write. Distinguishing an application trap
from a transport fault requires external evidence. These obligations
are not a proof of an arbitrary host program or storage implementation.

## Physical implementation

* [Powered netlist and clock traces](gates/README.md)
* [Hierarchical GDS connectivity and device extraction](layout/README.md)
* [From individual switch traces to sampled pad values](layout/waveforms.md)
* [Transistor-level digital contracts](devices/README.md)
* [Independent Magic and Netgen extraction](physical/README.md)
