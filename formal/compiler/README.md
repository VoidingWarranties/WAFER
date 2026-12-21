# A Wasm boot image with a proof for every input

This path runs the validator on the same processor that executes the guest.
It has two immutable components.

* [`boot/eval.wasm`](../../boot/eval.wat) is a 308-byte WebAssembly 1.0 module
  with a loop, two initialized byte tables and a private import
  `wafer.store : i32 → i32`.
* [`boot/prepare.rom`](../../boot/prepare.rom) holds a program represented by
  22,178 pairs of earlier references. Its source is
  [`Request.prepare`](Request.v) and its dependencies in
  [theories](../theories), including the binary decoder, instruction and
  module type checkers, linker, segment checks and image journal.

The evaluator fetches a storage operation from memory, calls the private
service, and uses the response to select its next instruction. The service
can discard, rearrange, split, test and allocate pairs and maintain a return
stack. It never decides the validity of a Wasm instruction. A transfer of
privilege to the guest permanently disables that service for the generation.
There is no new ASIC instruction and no modification to the guest bytecode.

This path trades time for a small interpreter and a mechanically checked
compiler result. The [C loader](../../boot/README.md) is faster. It has
a separate permission table, a checked receipt option and
[concrete proofs for individual runs](../corpus). Only the evaluator has a
universal proof that the bytecode itself implements the decision procedure.

## Check the compilation

1. [`wafer_terms.mlg`](wafer_terms.mlg) reads the elaborated Rocq
   definitions. [`translate.py`](translate.py) generates both tree programs
   and proofs about them. The build checks 411 definitions. The trust
   boundary is the statement in [`TreeBoot.v`](../theories/TreeBoot.v)
   and its proof checked by the kernel. A mistake in the term reader or
   generator has to pass that check.
2. [`Sapling.v`](../theories/Sapling.v) defines the language.
   [`TreeControl.complete`](../theories/TreeControl.v) implements its
   evaluation rules via a storage instruction sequence. The ROM packer
   shares equal subtrees. [`TreeImage.packed`](../theories/TreeImage.v)
   proves that its exact bytes decode to the checked program.
3. [`TreeWasm.ready`](../theories/TreeWasm.v) checks the frozen module
   and its only import. [`TreeLoop.execution`](../theories/TreeLoop.v)
   proves the WasmCert reduction. The clock proof checks each allowed
   control-table case. [`TreeDelivery.complete`](../theories/TreeDelivery.v)
   stitches these cases into an execution on the powered netlist with
   the same stored result. The arithmetic for an uninterrupted boot is
   `704 × storage operations + 242` active guarded clocks. Count one more
   clock for the standalone processor reset.
4. [`TreeInit.certified`](../theories/TreeInit.v) builds the addressed
   heap from the firmware and raw inputs. [`TreeCache.collection`](../theories/TreeCache.v)
   proves the mark and relocation passes against a simpler list specification.
   The indexed service and list model agree on every response, including
   faults. [`TreeDock.grant`](../theories/TreeDock.v) preserves the
   physical trace and the decision in both directions.
5. [`TreeStage.decide`](../theories/TreeStage.v) reads the final result.
   For a success it decodes the frozen source again to recover descriptors
   and checks the exact proposed rows. This part of the external controller
   does not run the instruction type checker. The processor has already
   decided whether the module is well typed.
6. [`WAFERProof.wafer`](../theories/WAFERProof.v) combines
   [the trace proof](../theories/EndToEnd.v) with the indexed bank,
   [actual admission command](../theories/TreeRunner.v), external
   firewall, powered macro and Wasm observations. See the
   [proof guide](../README.md) for prerequisites. Run `make rocq-tree`
   to regenerate the proofs, audit their assumptions and replay them.
7. [`ReleaseProof.wafer`](../theories/ReleaseProof.v) connects this result
   to the metal and device traces of the exact layout. Run `make rocq-wafer`
   for [the combined theorem and concrete witnesses](../release/theorem.md).

## Reading the theorem

The same firmware and physical traces support two choices of client.

* **Standalone.** `wafer-tree` creates its import objects from the
  catalog and uses the [typed host](../station/README.md). The
  `finished` clause gives a response history, final publication flag,
  WasmCert reductions and effects on objects. With this service a
  completed invocation has status 0–7 or witnessed stack exhaustion
  (9). `prefixes` also deals with an unfinished call. `executions`
  gives existence under fair service for the permitted request and
  response histories. A guest that loops can keep running.
* **Embedding with existing objects.** `clients` covers any
  [matching catalog and store](../theories/Claims.v). For example two
  labels can describe the same live mutable object. The directory and
  the matching store determine its address. [`TreeClient.read`](../theories/TreeClient.v)
  checks the journal and recovers those exact addresses. Failed preparation
  leaves the supplied store unchanged. A grant commits the WasmCert
  instance, including segment copies into pre-existing objects.
  [`TreeClientCalls.correct`](../theories/TreeClientCalls.v) uses the
  address, invocation and service conditions of `Deploy.fits` and
  `Session.available`. A legal caller invokes start once if present,
  requests typed native exports and stops after a failed start or
  transport fault. The proof covers bounded pulses for safety and
  fair schedules for realizing terminating requests. Supplying an
  arbitrary board controller or a second executing instance still
  requires establishing those contracts. This clause is a theorem
  about the generic client. The CLI implements the standalone profile.

[`TreeResult.finish`](../theories/TreeResult.v) classifies partial and
completed boot traces. A partial trace remains linked to the boot phase.
Sufficient service delivers a result even on malformed input or a full
private bank. [`TreeDuration.physical`](../theories/TreeDuration.v)
also supplies a cheap sufficient memory test using
`7 × initial bound + 7 + 3 × operations ≤ 7 × capacity`.
This test needs no assumptions about how many pairs are reclaimed.
The exact capacity check can succeed when this estimate is too high.

## Try the extracted service

Use the pinned Rocq, HDL and WABT tools from the repository root.

```sh
make tree-station-test
wat2wasm formal/pilot/add.wat -o build/add.wasm
ulimit -s 262144
build/rocq/wafer-tree --measure 3000000 build/add.wasm
build/rocq/wafer-tree --trace build/add.wasm --call add
```

The first command after `ulimit` uses [`TreeCompute.scan`](../theories/TreeCompute.v).
It returns the number of storage operations, predicted active clocks, and
the entire output word list. It has its own operation budget and never
publishes a guest. Its proof establishes the exact count and result of a
successful evaluator run. The second command drives the Verilated
processor and firewall through every cycle and runs the guest. The default
limit of three billion total clocks covers this example. Use `--limit` to
select a different watchdog. A watchdog stop revokes the seal. It does
not certify invalidity or nontermination.

`--catalog COUNT FILE`, `--seed`, `--call`, `--get` and the typed callback
log follow the [hosted service](../station/README.md). Without a catalog,
the tree runner uses an empty hosted environment. The executor keeps the
imported state, sparse objects and typed callback history between calls
to the same instance. A trapping start prevents publication.

## Limits and costs

* Candidate and catalog blobs each have a 1 MiB transport limit. The catalog
  count is a 32-bit unsigned integer. Each address arena has at most
  8,388,608 slots, including the leaf at address zero. The same bound applies
  to the combined stack depths. This is an abstract capacity bound.
  A map node, garbage-collector workspace or OCaml heap object can take
  more space than a raw pair of addresses.
* Before allocating a pair, collect when the heap is full or its current
  size is a multiple of 65,536. [`TreeProfile.classify`](../theories/TreeProfile.v)
  proves the exact condition for finishing with status 0 under this policy.
  A boot-time status 10 on a conforming, sealed interface witnesses a
  capacity failure. An environmental fault is a separate possibility when
  the interface assumptions fail.
* A normal termination of the evaluator can report malformed bytes,
  type errors, missing or incompatible imports, segment bounds failure,
  workspace exhaustion or a bad catalog. The journal is limited to 65,536
  rows, each six 32-bit words. [`HostFit.room`](../theories/HostFit.v)
  separately enforces the guest ABI limits. Guest stack exhaustion is
  status 9, with a proof of a full stack and a matching Wasm prefix.
* The [official corpus profile](../corpus/tree.json) measures storage
  operations using [the C++ model](../../tools/tree_store.cpp).
  All 2,527 binaries matched the independently extracted receipt checker.
  The largest heap used 786,432 slots, and the largest combined stack used
  73,997 entries. The total of 16,653,096,470 operations predicts
  11,723,780,526,414 active boot clocks, about 13.57 days at 10 MHz before
  external stalls. Run `make tree-sweep CORE=/path/to/spec/test/core` to
  reproduce these measurements. Use `make tree-station-sweep` with the same
  `CORE` setting to check the exact move count and every output word
  independently with the extracted service. Both sweeps skip the pin clocks.
  The [finite-run certificates](../corpus/arena.md) check these counts
  by kernel computation and connect the timing and guest replies to
  traces on the digital macro. Use `make rocq-profiles` with the same
  `CORE` setting for that proof.
* The [addition example](../pilot/add.wat) requires 2,030,540 storage
  operations and 1,429,500,402 active boot clocks, about 143 seconds at
  10 MHz. Its guest invocation takes 286 active clocks. The controller
  can take additional clocks to service a request.

## Boundaries

The proofs reason about the digital macro in the pinned GDS, the separate
firewall AIGER, and the Gallina services. Running the binaries also relies
on extraction, primitive mappings, the OCaml compiler, runtime, file I/O,
pin bridge and simulator. The Python test driver and C++ model have their
own tests. Their executions are independent evidence. The storage
implementation is intended for a host or external memory system, and is
far larger than the on-chip state. The tiny closed-module FPGA demo has
a different purpose. FPGA place and route, physical RAM, pad-level timing,
the shuttle wrapper and manufactured silicon remain outside the proof.

Coq 8.18 emits invalid OCaml for a primitive array literal of this size.
[`freeze.py`](freeze.py) embeds the same little-endian bytes in the binary
and constructs the array. The extracted loader still decodes the word
pairs. In the proofs the exact array comes from the file embedding and
is checked by `TreeImage.packed` and `TreeSeed.frozen` independently.
