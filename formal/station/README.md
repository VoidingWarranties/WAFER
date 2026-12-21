# A standalone WAFER controller

The validator runs on the simulated ASIC before the first guest instruction.
The service on the far side of the FPGA guard comes from Rocq extraction.
It supplies record storage, checks the frozen receipt against the original
input and resolves requests. One generation installs a single instance.
Choose either a closed application or a typed catalog. Use
[the checked Python host](../checker/README.md) for an application
that shares live objects or function implementations across instances.

## Running it

Use the [locked switch](../README.md), the PDK and tools for
[the routed proof](../release/README.md), and Verilator. The simulator
targets 64-bit Linux with OCaml, Zarith and a C++ compiler.

```sh
make station-test
printf '%s\n' '(module (func (export "add") (result i32) i32.const 40 i32.const 2 i32.add))' |
  wat2wasm - -o build/add.wasm
build/rocq/wafer-run build/add.wasm --call add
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

## Imports and callback traces

Pass `--catalog COUNT FILE` before the candidate. The file uses the
[boot ABI](../../boot/README.md). Each catalog row describes one host
object. Repeating the same import resolves to the same object. Distinct
rows can have identical initial values without aliasing. The reference
service supplies the specified scalar bits, initially zero memory and
initially empty tables. An imported function logs all typed arguments.
For a single result it returns the first argument of the result type
or the all-zero value if no argument matches. This is a specific
WasmCert host with no operating system services.

```sh
PYTHONPATH=tools:test:formal/corpus python3 formal/station/fixtures.py --out build/fixtures
build/rocq/wafer-run --trace --catalog 2 build/fixtures/aliases.catalog \
  build/fixtures/aliases.wasm --get left --call next --call stop 255 \
  --get right --get other --call read
build/rocq/wafer-run --seed 3 --trace --catalog 9 build/fixtures/hosted.catalog \
  build/fixtures/hosted.wasm --call last --call indirect 9223372036854775808 4294967294 \
  --call trap --call last
make rocq-host
```

The first example starts at 40. The start function writes 41 through
the second alias. The next invocation returns 42. The third turn writes
255 before trapping. The global named `right` contains 255, the separate
global named `other` still contains 40, and `read` returns 255.
In the second example the final byte changes from 90 to 33 despite the
trap. The indirect call passes a negative zero and returns its exact bits.

The optional phase events contain an active clock count and a cumulative
callback count at each normal handoff. The final callback events are in
chronological order, with types and unsigned bits. A trapping start can
have callbacks even though no export is ever published. The final
summary includes stalls in the per-phase totals, counts stalls separately
and covers control edges in the overall total.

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
  and watchdog cutoff.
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
* [EchoHost](../theories/EchoHost.v), [HostImage](../theories/HostImage.v)
  and [EchoContract](../theories/EchoContract.v) realize typed callbacks,
  persistent global aliases and sparse imported objects. The controller
  distinguishes a root import, a call from guest instructions and a
  table dispatch. A direct host invocation takes 117 active clocks with
  no result and 130 with one result. Neither cost includes external waits.
* [TagSystem.refine](../theories/TagSystem.v) recovers the grant, committed
  store, start count, raw arguments, results, traps, callback histories and
  publication from completed runner transactions.
  `TagSystem.reduces` connects ordinary results and traps to WasmCert
  reductions. `TagSystem.encode` constructs transactions from checked runs.
  [TagReject](../theories/TagReject.v) handles denial and isolation.
  [TagCases](../theories/TagCases.v) combines the executable controller
  with the exact macro, guard, ROM and input bytes. The examples include a
  trapping start with an observable host call and the cases above.
  [Individual certificates](../corpus/README.md) can be generated for
  other programs, raw catalog files and sequences of calls.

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
