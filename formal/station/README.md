# A standalone Sable controller

The validator runs on the simulated ASIC before the first guest instruction.
The service on the far side of the FPGA guard comes from Rocq extraction.
It supplies record storage, checks the frozen receipt against the original
input and resolves requests. It exposes a single closed instance. Use
[the checked Python host](../checker/README.md) for typed imports, shared
objects and the full reference suite.

## Running it

Use the [locked switch](../README.md), the PDK and tools for
[the routed proof](../release/README.md), and Verilator. The simulator
targets 64-bit Linux with OCaml, Zarith and a C++ compiler.

```sh
make station-test
printf '%s\n' '(module (func (export "add") (result i32) i32.const 40 i32.const 2 i32.add))' |
  wat2wasm - -o build/add.wasm
build/rocq/sable-run build/add.wasm --call add
make station-spec CORE=/path/to/spec/test/core
make rocq-station
```

The invocation above publishes the instance and returns 0x2a. Its 470,822
boot clocks and 286 invocation clocks include the terminal sample for
each phase. The overall count includes the driver's reset and handoff
edges as well. A nonzero `--seed N` before the file inserts stalls and
noise at record responses. `--limit N` bounds total clocks, by default
100 million. On timeout the bridge drops the seal and checks revocation.

Repeat `--call NAME [BITS ...]` and `--get NAME` to use the same instance.
Arguments and results are unsigned bit patterns, including floats. Pass
names as hex bytes with `--hex-name` for functions and `--get-hex` for
globals. The zero-length name is valid. The JSON stream distinguishes
publication, reads, individual returns and the final supervisor status.
A call's status carries the trap code even if the command stream later
completes successfully. The process exits with 2 on interface errors,
3 on failed preparation or start, and 4 on timeout.

The [station tests](../../test/station.py) use a 1 GiB process limit.
They include a 4 GiB linear memory, a table of 4,294,967,295 slots,
overlapping segments, a crossing store, a read of the last legal byte,
failed growth, growth across calls, a null indirect target, a start trap,
a spinning guest and preservation of raw NaN bits. The
[suite adapter](../../test/station_spec.py) runs the independent binaries
in fresh processes. It preserves command order per instance and accounts
separately for text syntax, registration, imports and calls to instances
that have shared exports with another module. No WABT validation or
Python service runs in the simulator.

## What the theorems check

* [RamPort](../theories/RamPort.v) and [RamLink](../theories/RamLink.v)
  relate positive-key maps to the specification store in both directions
  through the actual gate and guard feedback loop. Region, address, width,
  fetch flag and little-endian data matter. A missing linear byte is zero.
  An absent control or operand word can produce a device fault.
* [SparseSegments](../theories/SparseSegments.v) and
  [SparseGuest](../theories/SparseGuest.v) prove the sparse initial image
  agrees with WasmCert allocation and instantiation. Memory and table
  sizes remain logical. Only the explicit patches have to fit in the
  host. [RamGuest](../theories/RamGuest.v) preserves the current size and
  effects on reentry. [GlobalRead](../theories/GlobalRead.v) proves that
  a named global read agrees with its represented WasmCert object.
* [RamRig.candidate](../theories/RamRig.v) handles arbitrary bounded
  input bytes and synchronized typed catalogs. It distinguishes accepted
  and rejected receipts, stack exhaustion, disagreement, device failure
  and watchdog cutoff. The standalone executable uses an empty catalog.
* [StationWire.session](../theories/StationWire.v) starts with candidate
  bytes, record pulses, initial hardware state and connected traces.
  [StationEnd.verified](../theories/StationEnd.v) gives the committed
  installation, the sequence of authorized entries with names and raw
  values, the start count, store continuity and the final publication
  pins. If every guest status is 0 through 7 it also yields a sequence of
  WasmCert reductions ending in the displayed return values or traps.
  Resource and service failures have separate embedding semantics.
* [StationWire.build](../theories/StationWire.v) proves existence in the
  other direction for a successful boot replay and a finite guest run
  with enough response opportunities. [StationDemo](../theories/StationDemo.v)
  discharges these premises for addition, a trapping start and the
  40 → 41 → 42 → 43 counter. The latter uses one start and two export
  calls. Its theorem quantifies over the initial hardware state.
  These proofs use the same physical macro and guard as the pin proofs.

## Boundary

The service model uses a correctly connected synchronous bus. During
service the seal is held, an accepted request has a ready pulse with
zeroed initial fault and word, and stalled pulses can have arbitrary
bounded data. The proof covers the pure extracted functions before
compilation and the stated mode and command protocol. The OCaml
extraction mappings, compiler and runtime, C and C++ adapters, Verilator,
reset sequencing by the driver and communication with physical RAM
remain implementation assumptions. The RTL simulation is an independent
check. The physical theorem concerns the archived ASIC and guard
netlist under the [release assumptions](../release/README.md).

A failed or inconsistent receipt never authorizes a guest. A boot cycle
budget is an embedding resource. A total decision procedure for checking
a receipt does not establish that the full compiled producer always
finishes with the right receipt. The general statement about that
producer remains separate from the replayed examples.
