# From an untrusted binary to metal and back

[`WAFERRelease.wafer`](../theories/WAFERRelease.v) gives a floorplan
read from the [SKY130 release GDS](../../targets/sky27a/gds/tt_um_wasm1_wafer.gds).
[The IHP proof](../../targets/ihp27a/rocq/) instantiates the same contract
on the IHP floorplan. On each floor, under any
admitted interpretation of contacts, the theorem connects two input
streams to the observable behavior of the digital processor and its
external controller. One stream contains the candidate Wasm binary. The
other contains the import catalog, accompanied by its entry count.

The [contract](../theories/WAFERRelease.v) uses one floor for the
general results, the board pin sequence and concrete runs. It covers
every contact relation within the verified bounds, and exhibits the
conservative interpretation. The linked guest that succeeds with the
echo service also boots with a trapping imported start on that floor.
The theorem identifies the installed guest by its candidate and
catalog, before considering either outcome of the call.

Use the [proof environment](../README.md) and [pinned SKY130 PDK](../../targets/sky27a/rocq/).
From a clean checkout, run

```sh
make rocq-wafer
```

The final command rechecks `WAFER.WAFERRelease`, three fault suites
and their transitive dependencies
with `coqchk -bytecode-compiler yes`. Check the end of
`build/rocq/wafer-replay.log` for success. The build also searches for
individual declarations in that log and checks the assumption reports
under `build/rocq`. [WAFERReleaseAudit](../theories/WAFERReleaseAudit.v),
[PanelAudit](../theories/PanelAudit.v) and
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

## Standalone and linked guests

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

**Starts and exports that name imports.** The service above enters
locally defined functions. [`HostedSystem.wafer`](../theories/HostedSystem.v)
also covers an entry that directly names a host function. The same
module can mix local entries and imports. [`HostedEntry`](../theories/HostedEntry.v)
resolves the name in the original module, checks its signature using
the full type context and follows the binding in the installed store.
The import list remains part of the machine image.

For this client the host supplies a handler satisfying
[`External.contract`](../theories/External.v) for every valid entry.
On success its changes to host state and shared objects must agree
with a WasmCert host application. It must preserve the required
descriptors, private ranges and representation of the guest.
[`HostedGuard`](../theories/HostedGuard.v) uses the memory bounds
monitor and requires the handler to respect the slot ranges.
The processor does not enforce the semantic honesty of that handler.

[`HostedExecute.direct`](../theories/HostedExecute.v) accounts for 117
active clocks for a void reply, 130 for a scalar and 72 for refusal,
excluding stalls. Status 10 records the failed service. A claim that
the host trapped requires evidence for that trap. Without it the
theorem gives a prefix ending at the host call.
[`HostedPanel.correct`](../theories/HostedPanel.v) covers completed
legal histories, including the publication decision and a physical
realization for every fair schedule of a finite reference sequence.
[`HostedScope.any`](../theories/HostedScope.v) covers the next call
stopped at an arbitrary pulse, even before the serializer has assembled
a record. It retains the earlier effects and both physical states.
For a pending call, [`HostedProgress.extends`](../theories/HostedProgress.v)
gives the continuation property from that prefix.
[`HostedDemo.callbacks`](../theories/HostedDemo.v) instantiates the
contract with the ten-turn callback fixture, starting with a direct
import and exercising an exported import and indirect calls.
[`HostedRefusal.trapping_start`](../theories/HostedRefusal.v) changes
the service for the same binary. A trapping imported start takes 72
active clocks and prevents publication. The `unavailable` lemma also
models a handler that reports no progress and makes no claim of a
Wasm trap. Run `make rocq-mailbox` for these proofs in isolation.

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
