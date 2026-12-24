# WAFER

## 01. WebAssembly 1.0 verification plan

**Goal.** Build a Tiny Tapeout processor whose behavior can be checked in Rocq, from an untrusted WebAssembly binary through execution on the exact SKY130 layout submitted for the project.

Start from the working WAFER core (`tt_um_wasm1_wafer`). Keep its byte bus, single clock and external storage. Put the validator and loader in a fixed WebAssembly boot program that runs on the same processor as the guest. Use Git history for [comparisons with the original Verilog](verification.md#historical-comparison).

### Architecture decisions

| Decision | What it gives us |
|---|---|
| WebAssembly Core 1.0 and WasmCert v1.0 | A fixed language target and mechanized rules for typing, instantiation and execution. Exclude all later proposals and WASI. |
| Kôika embedded in Rocq | One typed source for processor rules, scheduling and proofs. Generate synthesizable Verilog for the Tiny Tapeout flow. |
| SMTCoq alongside Kôika | Check solver certificates for equivalence between the formal circuit and the actual routed gate logic. |
| Verified hierarchical layout versus schematic (LVS) | Check cell identity, pins and physical connectivity against the powered netlist using the exact GDS bytes. |

### Two levels of assurance

**Main deliverable.** Prove that the submitted macro implements the specified behavior under named standard-cell, timing, storage and host contracts. Ship replayable proofs and the exact artifacts they cover. The target is the project macro inside the shared Tiny Tapeout chip.

**Proposed extension.** Derive the digital behavior of the standard cells from their transistor networks. Track analog characterization, fabrication and full-shuttle integration separately.

> **First decision point.** Check one small example across WasmCert, Kôika and SMTCoq before committing to the full rewrite. Milestone A defines the test.

Plan dated 19 December 2026 • Reference design `b776644` • [Implementation and evidence](results.md)

The following sections preserve the original goals and estimates. The
[results](results.md) describe the implemented scope, including milestone H,
the remaining trust assumptions and the steps to replay the proofs.

## 02. Delivery order

Each milestone ends with evidence another engineer can reproduce. Begin with one small example that exercises the interfaces between the three proof tools. Establish full coverage in the following stages.

| Milestone | Needs | Evidence required to finish |
|---|---|---|
| **A · Proof build** | Baseline | One locked toolchain checks a Wasm addition example down to mapped gates and rejects a deliberately changed output. |
| **B · Processor** | A | The Kôika rules, wrapper and generated Verilog implement the entire 1.0 instruction set and pass the retained regressions. |
| **C · Execution** | B | For any well-formed instance, machine steps refine Wasm steps. Progress, traps and resource failures have separate proofs. |
| **D · Boot program** | A | The exact validator and loader bytes have a checked initial image and a proof of correct rejection or instance construction. |
| **E · Integrated boot** | C, D | The store controller enforces isolation. A checked handoff composes boot, optional start and guest execution. |
| **F · Routed logic** | B | Checked certificates connect Kôika to the final powered netlist, including all pins, registers and reset behavior. |
| **G · Hierarchical LVS** | F | A Rocq checker establishes physical connectivity of the exact submission GDS under named cell contracts. |
| **H · Cell proofs** | Cell library | Proposed follow-on. Prove the used cell variants from extracted devices and substitute their theorems into G. |

### How to schedule the work

After A, develop D against the abstract machine while implementing B. Prove one instruction family at a time as its hardware becomes available. Prototype G on a tiny routed design in parallel. Combine C, E, F and G only after checking that they refer to the same build and interface definitions.

### Effort and uncertainty

Budget the compiler integration, floating-point proof, loader proof and geometry checker separately. Use the pilot to measure proof reuse, certificate size, memory and replay time before committing to a delivery date. Initial estimates are **7–16 person-months** for hierarchical LVS and **13–29 additional person-months** for device extraction and switch-level proofs. These are planning ranges for the physical work alone. Re-estimate after a representative clocked cell and a routed block.

## 03. The proof target

**A · Proof build.** Fix the language and observations before changing the hardware. Target the W3C recommendation of 5 December 2019, including mutable global imports and exports. Use WasmCert’s dedicated v1.0 release.

### What the final theorem should say

For every candidate byte sequence, allowed import environment and supported resource configuration, each behavior of the checked macro and conforming store must be permitted by the corresponding specification. The observations include return bits, traps, host calls, visible memory, tables and globals. Internal bus traffic and arithmetic cycles may take many steps per Wasm reduction.

**Proof direction.** Each arrow justifies the behavior on its left using the model to its right.

`GDS` → `Powered gates` → `Kôika circuit` → `Scheduled rules` → `Wasm behavior`

The boot proof supplies the link from raw bytes to the initial Wasm configuration. The execution proof covers the loader first, then the guest.

| Case | Required result |
|---|---|
| Malformed, invalid or unlinkable input | Report the correct failure phase. Never enter guest code. Distinguish a valid module that exceeds capacity. |
| Valid input within limits | Construct the specified instance, run its start function if present, then allow calls to its exports. Prove acceptance as well as sound rejection. |
| Running guest | Each observable prefix has a matching execution. Show that fair service rules out internal deadlock. A guest may itself run forever. |
| Reset, exhaustion or device failure | State separate embedding outcomes. Prove safety during arbitrary finite stalls and reset. Require eventual responses only for progress. |

### Resolve the toolchain first

WasmCert v1.0 declares Coq 8.16–8.17. Kôika documents 8.18. Current SMTCoq targets Rocq 9, with older releases for 8.17 and 8.18. Try an 8.18 build with the matching SMTCoq release and a reviewed WasmCert port. If necessary, port the pinned semantics forward together. Record all changes and recheck dependencies in one kernel.

> **Pilot acceptance.** Start from an independently checked instance for a function computing `40 + 2`. Prove the Wasm result, observe 42 through a stalled bus, and check a tiny mapped implementation. Invert an observed result bit and require a counterexample. This pilot assumes the initial image. D and E discharge that assumption for guest modules.

## 04. The processor in Kôika

**B · Processor.** Make typed Kôika rules the source of truth. Generate Verilog for synthesis. Use the pre-rewrite Verilog in Git history for optional cycle comparisons. Run the SAT monitors and fault tests directly on the generated RTL.

### Retain the physical interface

Target `tt_um_wasm1_wafer` on SKY130A at 10 MHz in the existing 3 × 4 tile envelope. Preserve the synchronous active-low reset, one outstanding transaction, byte-wide data path at the pins and direction mask `0xfc`. Model the wrapper, pin values and output enables explicitly in Rocq.

Partition the machine into transfer, fetch and decode, stack and control, memory, and arithmetic rules. Give each rule explicit preconditions, effects and ownership of live registers. Define a schedule with deterministic priority for reset, accepted faults and normal work. Preserve a single rising-edge clock.

Keep the original store tags and 32-bit indices where possible. A design change needs a stated proof benefit or a measured physical need. Record the consequence for the host, test harnesses and existing module images.

### Simplify where proofs get smaller

| Design choice | Proposed decision and evidence |
|---|---|
| Shared adder | Keep the 65-bit result as a 64-bit sum plus carry. Define one add/subtract operation with explicit carry and no-borrow lemmas. Division, comparisons, square root and floating-point multiplication consume that extra bit. |
| Working registers | Keep the three 64-bit arithmetic temporaries on chip. A narrower implementation introduces partial values, more states and extra stall or fault cases if data spills to the store. |
| Control logic | Use typed states and records. Share decode, bounds and stack lemmas. Separate operations with different invariants even when synthesis later shares hardware. |
| Area reductions | Evaluate one change at a time. Compare invariant count, proof maintenance, replay cost, latency, mapped area and routed timing. Adopt a change only if it simplifies verification and meets the physical budget. |

> **Acceptance.** Cover all 172 opcodes and reject extensions. Compare architectural results and host-visible effects against the reference under randomized stalls. Reuse cycle-exact vectors where schedules agree. Review any intentional latency change and regenerate the matching timing expectations.

## 05. From clock cycles to Wasm steps

**C · Execution.** First prove the processor correct for a well-formed machine image. This theorem will apply both to the fixed boot program and to the instance it produces.

Define a relation between WasmCert configurations and hardware state at instruction boundaries. Relate the byte PC and block map to continuations, value slots to operands and locals, control records to labels and call frames, and external objects to the Wasm store.

### Obligations inside an instruction

| Area | What must hold |
|---|---|
| Fetch and control | Decode the original bytes, including valid padded LEBs. Prove label heights, branch result arity, loop targets, call frames, zeroed locals, returns and indirect-call signature checks. |
| Memory | Check the unsigned base, offset, carry and final byte before issuing a store. Preserve previous effects on traps. Growth exposes zeroed pages or returns −1 without changing memory. |
| Integers | Prove modular arithmetic, masked shifts, rotates, bit counts, signed comparisons and division. Distinguish division overflow from the corresponding zero remainder. |
| Floating point | Derive binary32 and binary64 results from the specification. Cover alignment, sticky bits, normalization, ties to even, subnormals, infinities, signed zeros and trapping conversions. |
| Progress | Show that every internal step advances the specification or decreases a well-founded measure. Split external waiting from internal work. Re-establish numeric latency bounds for the new schedule. |

### Give failures a precise meaning

Relate status codes 1–7 to Wasm traps. Show that validated code with an intact image cannot hit the invalid-encoding path (8). Distinguish stack exhaustion (9) and transport faults (10) from Wasm operations that trap. A host-call fault needs its own case because the same signal can report a host trap.

### Preserve observable bits

WasmCert v1.0 chooses deterministic NaN values. WAFER may choose a different permitted payload. Audit each operation against the W3C rules. Where necessary, parameterize the model by an allowed choice and justify the adaptation. Later reinterpretation can observe the exact bits. Prove bit preservation wherever required.

> **Acceptance.** Map every opcode and trap path to a checked lemma. Include full and overflowing stacks, the last byte of 4 GiB, failed growth, null table entries and infinite guest loops. A finite regression suite remains independent evidence.

## 06. A validator and loader written in Wasm

**D · Boot program.** Run a fixed WebAssembly 1.0 module first. It reads an immutable snapshot of the candidate binary as data. The same processor will execute the guest’s original instruction bytes after successful preparation.

### Break the bootstrap dependency

Build one small boot image offline. In Rocq, check its exact bytes, types, private memory, function records, block map and entry point directly. Prove the behavior of the final boot bytecode against the abstract Wasm semantics. A source-level proof needs a checked connection to that bytecode. The boot program never needs to certify itself at run time.

Keep the proof order explicit. First show that C applies to every correctly prepared image, including the fixed loader. Then show that running this loader produces an image satisfying the same preconditions for the guest.

### Prove the four jobs of the boot program

1. **Decode.** Specify a byte-to-module relation for the 2019 grammar. Prove full consumption, section and body lengths, ordering, UTF-8 names, reserved bytes, opcode whitelist and width-correct LEB encodings. WasmCert v1.0 calls its parser experimental and unverified.
2. **Validate.** Connect the implementation to WasmCert typing. Check indices, type stacks, unreachable code, labels, branch tables, constant expressions and module-level constraints. Prove soundness and completeness within declared capacity.
3. **Link.** Resolve functions, globals, memory and table imports against typed objects. Check limits and mutability. Preserve shared object identity. Signature IDs must agree exactly when the parameter and result types agree.
4. **Instantiate.** Compute descriptors, PC boundaries, initial globals and segment destinations. Check all segment bounds before writing shared objects. Relate allocation, initialization, exports and the optional start index to WasmCert’s instantiation relation.

### Keep failures distinct

Malformed input, type errors, missing imports, invalid segment placement, exhausted workspace, a trapping start and a storage fault require distinguishable outcomes. Specify finite space and termination bounds for parsing and validation, independently of guest behavior.

> **Acceptance.** The theorem covers the exact shipped boot image and arbitrary candidate bytes. A valid nonminimal encoding must survive. Truncated bodies, forbidden instructions and out-of-range segments must fail at the appropriate stage.

## 07. Boot, handoff and external storage

**E · Integrated boot.** Keep the existing pin protocol as the first design choice. Extend the external store controller to select the active image and enforce permissions. Today’s FPGA demo reads a prepared ROM for one closed module. Python and WABT currently do the validation.

### State changes at the store boundary

| Phase | Permitted behavior |
|---|---|
| Boot | Select the checked loader image. Give it private stacks and memory. Expose bounded reads of the candidate and typed imports, and writes to staging through restricted host calls. |
| Prepare | Protect the source snapshot and staged metadata from substitution. Bind execution to the bytes that were checked. Reject unauthorized addresses, overlap and overflow. Keep incomplete records inaccessible to a guest. |
| Start | On successful preparation, revoke loader privileges and select the guest image. Reset the execution engine while preserving the instance. Invoke its optional start exactly once. |
| Invoke | Publish exports after start succeeds. Preload arguments and invoke one function at a time. Preserve the instance and any allowed shared mutations across calls. |
| Abort | Discard incomplete transfers and staging. A trapping start prevents publication. Preserve side effects already committed to shared objects according to the specification. |

### Make the interface a proof obligation

Reuse the host mailbox where possible. The controller grants privileges from its boot phase and image identity. A guest cannot regain them by choosing an import name or function index. The boot program decides validity and linking. No new Wasm opcodes are needed.

Prove stable outputs during waits, one transfer per accepted beat, atomic completion of writes, fault handling and reset at every beat. Separate cold boot from resetting the core between calls. Retain one active invocation per core. Model cross-instance calls through a host that preserves the caller’s context.

> **Acceptance.** Implement a closed-module path first, then test typed imports and shared objects. Prove the controller refines the store contract for the supported configuration. Until that proof exists, state the external controller as an assumption. FPGA bitstream and board assurance have separate boundaries.

## 08. From Kôika to routed gates

**F · Routed logic.** Validate the output of every build. Kôika’s compiler theorem connects a scheduled cycle to the next value of each compiled register. Extend that result to the complete pin interface, reset and sequences of cycles.

### Check the two endpoints independently

1. **Reference circuit.** Use the circuit computed in Rocq from the typed program and schedule. Give inputs, outputs and external functions an explicit cycle semantics. Include the Tiny Tapeout wrapper and all output enables.
2. **Implementation.** Check the exact final structural netlist against a restricted grammar. Resolve every cell, port, constant and wire. Reject unsupported constructs, unknown models, combinational loops and undriven observable signals. Account for unused inputs and arbitrary power-up state.
3. **State mapping.** Let an external tool propose register correspondences. Prove reset establishes the relation and every edge preserves it. Where registers match one to one, compare all next-state and output bits for arbitrary paired states and inputs. Retiming or state recoding requires a stronger relation.
4. **Certificates.** Construct a Boolean comparison whose satisfying assignments are mismatches. Prove the encoding correct. Use SMTCoq to check supported solver certificates for unsatisfiability. Split large obligations by output or subcircuit and prove that the parts cover the whole circuit.
5. **Powered netlist.** Check supplies, body connections, ties and physical-only cells. Prove that the logical projection of the powered netlist used for LVS is the design checked above. Include clock, reset, data and output-enable wiring.

### Keep the comparison independent

Today’s Yosys and ABC check compares two designs derived through Yosys. In F, compare against the internal Kôika circuit even if the generated RTL passes every regression. A solver proof about an unrelated formula cannot establish equivalence. Tie each certificate to the exact comparison built in Rocq.

### Conditions for trusting the result

The comparison starts with Kôika’s internal circuit and ends with independently interpreted build artifacts. The acceptance theorem must depend only on the checked endpoints and explicit assumptions.

> **Acceptance.** Recheck the proof in a clean environment. Mutate a state correspondence, gate input, enable or reset polarity. Require rejection. Missing certificates, unsupported cells and timeouts leave the build unverified.

## 09. Verify hierarchical LVS

**G · Physical connectivity.** Establish that the submitted GDS contains the expected cells and that two corresponding terminals are connected exactly when the powered schematic places them on the same net. Wire names and instance ordering may differ.

### Close the gap in the current flow

The saved run enabled GDS design-rule checking and set `MAGIC_EXT_USE_GDS` to false. Magic extracted the DEF with LEF cell abstracts. Netgen matched that circuit to powered Verilog with cells treated as black boxes. First add conventional extraction of the exact submission GDS and repeat LVS as an independent engineering check.

### Build a restricted checker in Rocq

| Check | Required evidence |
|---|---|
| Exact input | Bind the theorem to the submitted bytes. Check GDS units, integer coordinates, layers, datatypes, hierarchy and transformations. Reject unsupported geometry. Document every excluded marker. |
| Cell identity | Check geometry against pinned cell masters, including orientation, ports and legal abutments. Check possible contacts with internal shapes. Account for all instances, top-level geometry, pins, supplies and wells. |
| No opens | For every schematic net, verify a spanning tree of actual conducting paths through metal, vias and contacts that reaches all its terminals. |
| No shorts | Prove exhaustive coverage of candidate contacts, including spatial partition boundaries. Every physical connection must stay within one schematic net. Check extra shapes and devices explicitly. |
| Composition | Prove that leaf summaries remain valid in context and that the resulting connectivity graph matches the powered netlist, up to a checked renaming. |

### Keep geometry checking tractable

Check each distinct cell geometry once, then validate each instance and its neighborhood. Partition routing into overlapping regions with a proof that every possible contact is considered.

Allow Magic, KLayout or a custom program to propose mappings and contact lists. Independently verify both their validity and their completeness against the geometry. Checking only a supplied SPICE graph would leave extraction trusted.

> **Acceptance.** On test layouts, remove a via, bridge two nets, swap a pin and alter a cell interior. Each fault must fail its intended check. Repeat the final proof on the exact packaged macro after any edit or stream conversion.

## 10. Derive cell behavior from devices

**H · Proposed extension.** Replace the assumed digital contract of each standard-cell master with a proof about its extracted device network. Verify each distinct variant once and reuse its result where placement and loading meet the contract.

### Use the routed design to size the work

| Existing SKY130 HD cells | Variants | Instances | First proof obligation |
|---|---:|---:|---|
| Combinational gates and buffers | 104 | 13,047 | Correct stable output and drive |
| Positive-edge D flip-flops | 2 | 641 | Capture and retention across cycles |
| Constant generator | 1 | 10 | Valid high and low under allowed loads |
| Fill, taps, decaps and diodes | 5 | 37,628 | Supply, body and signal effects |
| **Total** | **112** | **51,326** | Recount after synthesis |

### Prove the cells in increasing order of difficulty

1. **Extract devices.** Derive gates, terminals, wells, contacts, sizes and device classes from the pinned layer rules. Compare against SPICE or CDL. Model resistors and diodes explicitly. Reject unrecognized structures.
2. **Start with a NAND.** Define NMOS and PMOS conduction, unknowns, floating nodes, charge retention and contention. For `nand2_2`, show every allowed stable input settles to the NAND truth table, with the output driven and no stable path shorting the rails.
3. **Tackle a flip-flop early.** For `dfxtp_2` and `dfxtp_4`, relate internal storage nodes to the abstract bit. Prove initialization under a valid clock history, capture, hold and preservation by induction under explicit delay, setup and hold assumptions.
4. **Compose.** Prove the switch model permits executions and all allowed trajectories satisfy the digital contract at sampling times. Check the assumptions at cell boundaries. Reuse lemmas across drive strengths only after verifying each variant.

**Acceptance.** Account for every signal-bearing and physical-only variant in the new build. Publish which contracts are proved and which still depend on characterization. Repeat the proof after any master changes.

> **Limit.** A switch-level theorem remains conditional on its electrical abstraction. Timed bounds and continuous voltage models are separate research goals. Keep conventional timing and electrical checks throughout.

## 11. What remains trusted

The main theorem concerns the digital behavior of the user macro together with a conforming external environment. Publish the exact assumptions beside each result so that a change to a library, controller or model can be evaluated independently.

### Trust after milestones A through G

| Boundary | Remaining reliance |
|---|---|
| Specification | Review the correspondence of the W3C text, WasmCert v1.0, our binary grammar, the selected numeric policies and the embedding’s visible outcomes. Record every semantic change. |
| Proof checking | Trust the Rocq kernel and the execution mechanisms used to replay proofs. Audit imported axioms and the connection between checked byte strings and delivered files. |
| External environment | Specify clock, reset, stable storage, isolation, memory capacity, host calls and eventual service. A controller proof can establish its logical guarantees. Physical RAM and host implementations still have contracts. |
| Cell library | Trust the approved cell geometry, port maps and behavior under stated operating conditions. H can replace the digital function assumptions for covered cells with transistor-level theorems. |
| Process and timing | Trust the interpretation of SKY130 layers and devices, timing and electrical models, operating limits and manufacturing process. Treat shuttle integration, pads, board wiring and silicon testing separately. |

### Components that may leave the trusted base

The Verilog generator, synthesis and routing tools, solvers and geometry search tools can produce evidence without becoming proof assumptions. Each tool can leave the trusted base once a sound checker covers the intended problem and its exact result. Apply the same rule to boot compilers, generated metadata and automated proof scripts.

### Audit the proof itself

Rebuild from pinned sources. Check the transitive assumptions of each release theorem with `Print Assumptions` and recheck compiled proof objects with the matching Rocq or Coq checker. Reject admitted goals, silent fallbacks and unreviewed axioms. Exhibit concrete configurations satisfying the premises so that inconsistent assumptions cannot hide errors.

> **Release wording.** Name the macro revision, assurance level and operating assumptions. Reserve claims about transistor behavior for the cells covered by H. Keep chip operation after fabrication as an empirical question.

## 12. Regression and release criteria

Treat the current implementation as a measured baseline. Re-run its checks on the replacement design and explain changes in cycle counts, area, latency and resource limits.

### Baseline to preserve or remeasure

| Evidence from the saved build | How to use it |
|---|---|
| 19,270 commands in 73 WG 1.0 tests | Run against the new core and boot path. Retain WABT, the Python loader and independent numeric oracles for differential tests. |
| 641 next-state bits and 24 output bits checked by Yosys and ABC | Retain the existing check as a diagnostic. Recompute the register map and prove F for the new build. |
| 65,535 value slots and 32,767 control slots | Test exact capacity and one beyond. Account separately for loader scratch, descriptors and store capacity. Keep at most one memory and one table per module. |
| 508.76 × 511.36 µm macro, 10 MHz, nine timing corners | Recheck placement, routing, antenna, power, interface timing, setup and hold. The saved worst hold margin was only +0.0566 ns. |
| 19 applicable Tiny Tapeout prechecks passed locally | Recheck the chosen shuttle’s current template and tile availability. Run the full physical flow and GDS checks on the final revision. |

### Keep old and new evidence distinct

Retain the existing Yosys SAT checks for decode, transfers, control, arithmetic and progress. Port their useful invariants to Rocq. For each changed datapath, recheck completion bounds and fault behavior. Run the old and new systems on the same modules and compare outcomes even when their cycle counts differ.

### Evidence to deliver together

- **Functional evidence.** Opcode and error coverage mapped to proof statements, retained SAT harnesses and mutation tests, conformance results, host tests and updated board vectors.
- **Proof evidence.** Dependency lock, reviewed patches, scripts, checked certificates, replay logs, resource measurements, proof assumptions and explicitly open obligations.
- **Physical evidence.** Exact Verilog, logical and powered netlists, cell data, PDK rules, constraints, extraction reports, GDS and pin abstract. Bind them to the proof inputs in a versioned manifest.

> **Release rule.** A fresh checkout must reproduce the evidence and independently replay the top-level result. Any changed input invalidates affected certificates until rechecked. Report conventional signoff and formal coverage separately. Shuttle ordering and submission require a separate decision.

## 13. Sources and revision anchors

### Project evidence

Paths below are relative to the WAFER checkout. The pre-rewrite source and measurements are available at `5651a31`. The [release manifest](../targets/sky27a/rocq/route.json) pins the Kôika design, layout, tools and PDK.

| Question | Primary source |
|---|---|
| What runs on the chip? | `docs/architecture.md`, `formal/rtl/Processor.v`, `src/wafer.v` |
| What does the environment provide? | `docs/bus.md`, `tools/wafer.py`, `fpga/README.md`, `fpga/wafer_store.v` |
| Which checks already exist? | `docs/verification.md`, `docs/implementation.md`, `test/`, `Makefile` |
| How was this layout checked? | [Packaged route and signoff](../targets/sky27a/rocq/README.md), [independent Magic and Netgen check](../formal/physical/README.md), [proof and test logs](../targets/sky27a/rocq/evidence.md) |

### Specifications and proof tools

- [W3C WebAssembly Core 1.0 recommendation](https://www.w3.org/TR/2019/REC-wasm-core-1-20191205/) and [WasmCert v1.0 release](https://github.com/WasmCert/WasmCert-Rocq/releases/tag/v1.0). Review its [unverified parser](https://github.com/WasmCert/WasmCert-Rocq/blob/v1.0/README.md#binary-parser-experimental), [module rules](https://github.com/WasmCert/WasmCert-Rocq/blob/v1.0/theories/instantiation_spec.v#L530-L545) and [NaN choices](https://github.com/WasmCert/WasmCert-Rocq/blob/v1.0/theories/numerics.v#L1486-L1500).
- [Kôika compiler correctness theorem](https://github.com/mit-plv/koika/blob/8921e30434d9e351c49df84c9aa14e72b0456ad0/coq/CompilerCorrectness/Correctness.v#L36-L48), [SMTCoq certificate interface](https://github.com/smtcoq/smtcoq/blob/main/USE.md#L14-L33) and [versioned releases](https://github.com/smtcoq/smtcoq/releases).
- [WasmCert dependencies](https://github.com/WasmCert/WasmCert-Rocq/blob/v1.0/coq-wasm.opam), [Kôika build instructions](https://github.com/mit-plv/koika) and [SMTCoq installation](https://github.com/smtcoq/smtcoq/blob/main/INSTALL.md). Treat joint compatibility as a milestone A experiment.

### Physical verification and research

- [LibreLane extraction switch](https://github.com/librelane/librelane/blob/3.0.17/librelane/scripts/magic/extract_spice.tcl#L27-L36), [KLayout LVS](https://www.klayout.de/doc/manual/lvs_overview.html) and [Rocq Graph Theory](https://github.com/rocq-community/graph-theory). Plan for custom verified extraction and checking.
- SKY130 HD examples for [NAND](https://github.com/google/skywater-pdk-libs-sky130_fd_sc_hd/blob/main/cells/nand2/sky130_fd_sc_hd__nand2_2.spice), [flip-flops](https://github.com/google/skywater-pdk-libs-sky130_fd_sc_hd/tree/main/cells/dfxtp) and [constant generation](https://github.com/google/skywater-pdk-libs-sky130_fd_sc_hd/blob/main/cells/conb/sky130_fd_sc_hd__conb_1.spice). Use pinned local device files. The installed constant generator uses resistors where the upstream example uses shorts.
- [HOL and COSMOS](https://doi.org/10.1007/3-540-55179-4_29) and [symbolic trajectory evaluation](https://doi.org/10.1007/BF01383966) provide precedents for transistor-level reasoning. [CoqInterval](https://gitlab.inria.fr/coqinterval/interval) and [ValidSDP](https://github.com/validsdp/validsdp) may help with real-valued bounds in a later study.
