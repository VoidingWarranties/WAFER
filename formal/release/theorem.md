# From an untrusted binary to metal and back

[`ReleaseProof.sable`](../theories/ReleaseProof.v) gives a floorplan
read from the [release GDS](route.json). On that floor, under any
admitted interpretation of contacts, the theorem connects two input
streams to the observable behavior of the digital processor and its
external controller. One stream contains the candidate Wasm binary. The
other contains the import catalog, accompanied by its entry count.

Use the [proof environment](../README.md) and [pinned PDK](README.md).
From a clean checkout, run

```sh
make rocq-sable
```

The final command rechecks `Sable.PanelExamples` and all its transitive
dependencies with `coqchk -bytecode-compiler yes`. Check the end of
`build/rocq/sable-replay.log` for success. The build also searches for
individual declarations in that log and checks the assumption reports
under `build/rocq`. [PanelAudit](../theories/PanelAudit.v) and
[PanelWitness](../theories/PanelWitness.v) list the declarations checked
at the top. The union of each of these sets uses the
[integrated assumption inventory](../corpus/assumptions.txt).
The geometry and circuit layer has a [smaller inventory](../layout/assumptions.txt).

## One execution

Read the two directions separately. The controller accepts an external
schedule of storage offers. Interrupt it after any number of offers during
boot. The next state and any observed result must obey the specified
protocol. If there are enough service opportunities, boot finishes and
the verdict agrees in both directions with the specification. A program
that loops after admission can continue indefinitely.

1. [`MetalProof.routed`](../theories/MetalProof.v) supplies the floor,
   terminals, placed switch networks, clock phases and connectivity.
   [`MacroRun.interval`](../theories/MacroRun.v) witnesses a finite
   stimulus and response log by a sequence of sampled voltages in the
   digital switch model. It includes the final stored bits.
2. [`Panel`](../theories/Panel.v) uses the **same log** to check those
   samples and the guard and store transactions. The initial state of
   both the macro and the guard can be arbitrary. The four cold-start
   edges, the preparation decision, reset gaps and launch requests are
   part of the log. Each command that holds the processor in reset also
   keeps the guard from issuing a storage request.
3. [`PanelBoot`](../theories/PanelBoot.v) follows the evaluator on the
   indexed heap. [`PanelStartup.precise`](../theories/PanelStartup.v)
   distinguishes unfinished transfers, a completed refusal, and an
   admission. It accounts for quota failure as well as the verdict
   produced by the [Wasm boot image](../compiler/README.md).
4. [`PanelSeries`](../theories/PanelSeries.v) carries the processor
   registers, external guard and RAM forward across turns.
   [`PanelSchedule.replay`](../theories/PanelSchedule.v) retains the pulse
   train selected for each turn, active clock count and replies. In
   particular a proof of existence under fair service must exhibit a
   trace under the schedule given by the caller.
5. [`MacroRun.join`](../theories/MacroRun.v) allows the intervals to be
   realized as one physical trace, including the commands. The trace
   may use different unobserved internal charges from those of the
   individual witnesses. The sampled log and boundary register values
   must agree.

## Two clients

**Standalone service.** [`PanelSystem.sound`](../theories/PanelSystem.v)
gives the observations, permitted status codes, effects, and a matching
execution of the [typed host](../station/README.md). For ordinary results
and traps the conclusion includes WasmCert reductions. Stack exhaustion
has its own prefix and capacity evidence. `partial` covers a further
command stopped at any pulse, including a partially serialized transfer.
`complete` gives the converse for the finite reference response histories
under fair service. The host controls which legal commands it requests.

**Existing store.** [`PanelEnvironment.correct`](../theories/PanelEnvironment.v)
uses a snapshot matching the store and import directory. A failure
leaves the store intact. On success the store is precisely the result
of allocation and initialization with the original import addresses.
For a guest that fits the deployment profile, the host supplies a
service satisfying [`Session.available`](../theories/Session.v).
[`PanelClient.correct`](../theories/PanelClient.v) then connects legal
completed conversations to Wasm behavior, the number of starts and the
actual publication signals. It also realizes finite reference runs with
fair service. A trapping start hides the exports. Commit precedes
start, so permitted changes to shared objects can survive that trap.

## Concrete witnesses and limits

[`PanelExamples.transactions`](../theories/PanelExamples.v) chooses
the conservative contact relation and a continuously ready service.
It exhibits runs on this floor from **every** initial register and
guard state, including addition returning 42, aliased globals, callbacks,
a trapping start and rejection of a later-language instruction.
Additional witnesses cover padded encodings, truncated bodies, invalid
types, missing imports, segment failure, a full workspace and a bad
catalog. The kernel checks the observations and the proof that physical
traces exist. It need not store billions of samples in the repository.

The scope is the digital project macro with the specified external
processing. See the [byte and heap limits](../compiler/README.md), the
[WasmCert corrections](../model/README.md), [switch assumptions](../layout/waveforms.md)
and [device abstraction](../devices/README.md). Clock timing, electrical
conditions, sealed input storage, catalog agreement, honest service of
host requests, and the binding of the proof inputs to the delivered
files matter. The proof checks the logic of the separate firewall.
FPGA implementation, OCaml extraction, physical RAM, the shuttle harness,
fabrication and post-silicon tests remain separate obligations.
