# Modules sharing a store

The last two observations in `linking.wast` are a useful test of a
loader. An imported memory and an imported table receive initializers.
The start function traps. No new exports become visible. Calling the
original owner must still read 104, the byte for **h**, from the memory
and obtain 57,005 from the new function in the table.

[`RelayExamples.routed`](../theories/RelayExamples.v) places that sequence,
and the other commands below, on the same floor as
[`ReleaseProof.wafer`](../release/theorem.md). Each script starts from a
fresh copy of the 13-object `spectest` environment. Within one script the
processor registers, visible objects, callback history, and guard
contexts persist across commands.

| WG script | Selected commands | Loads | Registrations | Invocations | Global reads |
|---|---|---:|---:|---:|---:|
| linking | All binary commands | 30 | 7 | 73 | 8 |
| imports | All binary commands | 102 | 2 | 29 | 0 |
| elem | From source line 333 | 3 | 1 | 9 | 0 |
| exports | Source lines 67–75 | 3 | 0 | 0 | 3 |
| **Total** | **270** | **138** | **10** | **111** | **11** |

Of the 138 loads, 61 publish, one traps during start, seven fail typing,
63 fail linking and six fail segment checks. Of the export calls, 83
return normally and 28 trap. Some of these commands also occur in the
independent tests.

## Replaying the checks

Use the [formal toolchain](../README.md), [route prerequisites](../release/README.md),
the locked WebAssembly 1.0 suite and WABT 1.0.36.

```sh
make corpus-coverage CORE=/path/to/spec/test/core
make rocq-relay CORE=/path/to/spec/test/core
```

The first command rebuilds the [command index](coverage.json).
Each file uses one-based command numbers from WABT. The ranges for
`load`, `closed`, `hosted`, `bind`, `invoke`, `read` and `text` partition
the commands. The additional `relay` range identifies whole stateful
sequences, including earlier commands that establish their context.

| Primary evidence | Commands | Checked observation |
|---|---:|---|
| load | 2,527 | Candidate, catalog, preparation outcome and duration |
| closed | 16,178 | Independent invocation on a persistent, closed instance |
| hosted | 35 | Independent invocation with typed imports |
| bind | 10 | Registration in the current directory |
| invoke | 79 | Additional calls in a shared or imported state |
| read | 11 | Global value in the current store |
| text | 430 | WABT rejection of malformed text, outside the binary proof |

The input audit rebuilds the statements from the pinned sources, compares
the manifests, and checks command membership. Run `make rocq-corpus` for
the independent certificates. The second command above regenerates and
checks [RelayCases.v](../theories/RelayCases.v) against the
[stateful proposals](relay.json). It compiles the proofs, audits
[theorem assumptions](../theories/RelayAudit.v), and recursively rechecks
`WAFER.RelayExamples`. This is a long run. The timing proposals cover
1,667,536,480 evaluator operations and 1,173,945,715,316 active boot
clocks before waits, control edges or guest execution. They include
catalog snapshots specific to these tests.

## What a successful check establishes

1. [RelayWorld](../theories/RelayWorld.v) threads a WasmCert store and a
   name directory through each script. Each installation must satisfy
   `Install.spec`. [RelayCatalog](../theories/RelayCatalog.v) reconstructs
   agreement with the current objects, including global contents and
   memory extents. The empty-catalog shortcut requires a proof that
   consulting the full directory would give the same installation.
2. [RelayGate](../theories/RelayGate.v) checks the snapshot and the
   start header. [TreeLedger](../theories/TreeLedger.v) establishes
   that the proposed operation count reaches the first halt within
   the private arena. [RelayClock](../theories/RelayClock.v) supplies
   an actual guarded boot, decision and commit under sufficient service.
3. [RelaySteps](../theories/RelaySteps.v) uses WasmCert's context
   interpreter and proves the resulting reductions. The executable trap
   unwinding is justified by the administrative trap rules.
   [RelayImage](../theories/RelayImage.v) keeps local function indices
   and adds service descriptors for store functions, including a table
   entry installed later by another instance.
4. [RelayBank](../theories/RelayBank.v) supplies the live objects and
   executes foreign callees on the external service. For each start
   or invocation [PulseRun](../theories/PulseRun.v) replays every active
   core clock. [RelayScreen](../theories/RelayScreen.v) checks the typed
   result bits, callback history, every global and every byte of every
   memory. It also checks function and table preservation. A local trap
   has status 1–7. A failed mailbox reply with status 10 must have a
   committed request, matching fault address and an actual Wasm
   reduction of the callee to a trap. Arbitrary service failures cannot
   satisfy this case. WasmCert's trap result omits a diagnostic string.
   The pin conformance suite additionally checks the ABI trap category.
5. [RelayRack](../theories/RelayRack.v), [RelayLaunch](../theories/RelayLaunch.v)
   and [RelayTurn](../theories/RelayTurn.v) select and update the
   appropriate guard. [RelayChain](../theories/RelayChain.v) joins the
   intervals into one macro trace per script, starting from arbitrary
   processor and guard bits, with a choice of any fair offer schedule.
   Registration and direct global reads are embedding operations.

## Deployment contract

There is one active processor. The external service provides a fresh
guard for a load and saves a 180-bit guard context for each published
guest. It freezes the other contexts. It must also protect the
directory, serve the live store, and run callbacks while the caller
waits. The proof checks these operations in the model. The context
selector, memory hardware and host processor have no verified FPGA
bitstream here. The small fixed-ROM FPGA demonstration is for a single
closed module.

These are finite witnesses for the listed scripts. They use up to
512 reference reductions per native invocation and 4,096 active clocks
per guest turn. Exceeding a replay bound fails the check. These bounds
do not constrain the processor. The [general client theorem](../release/theorem.md)
has a separate service contract and covers arbitrary applications
within its stated profile.
