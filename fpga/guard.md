# Boot and invocation front end

[`sable_guard.v`](sable_guard.v) is synthesizable off-chip digital logic.
It connects the eight-bit Sable protocol to one synchronous, backpressured
64-bit record interface. It is separate from the closed example ROM in
`sable_store.v`. The test fixture connects the generated processor and
guard to the [boot store](../tools/boot.py). A board integration still
needs the memory backend, host service and a way to lock authenticated
images. No new ports appear on the Tiny Tapeout macro.

## Host protocol

* Keep `cold_n` low for at least two rising edges. The backend must
  discard any in-flight request. Lock a fresh generation of the exact
  ROM, candidate, typed catalog and private loader memory, then assert
  `sealed`. Keep it asserted until a new cold reset. Loss of the seal
  disables all access immediately and aborts the generation.
* `boot_bank` selects the private loader image. Its first two edges hold
  the core in reset. Preload the three arguments and entry index before
  releasing reset. The [ROM ABI](../boot/README.md) specifies the bytes.
  The guard rejects mailbox access and growth during boot. It protects
  both input buffers over their entire capacity, including straddling
  stores, and checks private code and memory bounds.
* During `preparing`, the boot bus is revoked. Read the report and journal
  out of band. Check, bind, and install them as in `materialize`. Assert
  `prepared` together with `prepare_ok` and `has_start`. A failed check
  aborts boot. Until that acknowledgment transfers, the core stays in
  reset. A boot trap leaves the rejection report available to the host.
* If present, `start_bank` selects the new instance with its start index
  and empty private stacks. The core spends two edges in reset, then
  executes the start. A trap latches `aborted`, preserves committed shared
  effects and blocks publication. Otherwise `published` authorizes the
  exported namespace until seal loss or cold reset.
* When `ready` is high, preload an exported function index and arguments,
  then pulse `launch`. The controller holds the core in reset for two
  edges before execution. Retain the instance across invocations. A
  one-cycle `done` pulse indicates a completed invocation. Read `status`
  and value slot zero for a non-void success. A guest trap ends that
  invocation, and another call is permitted. A host must consume each
  result before issuing the next call.

## Synchronous request interface

A request has `req_header`, `req_addr`, `req_data` and `req_fetch` with the
[byte protocol's](../docs/bus.md) fields. The low data bits hold the
little-endian payload. The fetch bit identifies opcode reads. A transfer occurs on a rising edge with
`req_valid && req_ready`. If `req_fault` is set on that edge, report the
fault and suppress **all** side effects. The guard forwards a write only
on the last payload beat. It fetches the entire `resp_data` word on the
first read payload beat, then shifts the rest out internally. Response
data and fault are ignored during waits. The input bus is zero outside
an acknowledged, successful read. A rejected write consumes its private
prefix and signals an error on the last byte, without a backing request. The backing store must enforce
per-object bounds, global mutability, mailbox identity and sparse memory
semantics. Keep guest objects disjoint from private boot storage even
when their numeric addresses coincide.

## Checks and limits

```sh
make guard-test guard-formal guard-negative guard-synth
make rocq-guard
# With the formal build environment and exact routed inputs
make rocq-serializer
```

The first command checks a combined Verilator model, Yosys temporal
induction, reset-reachable negative controls and stand-alone iCE40
synthesis. The synthesis count excludes memory, the CPU and host logic.
The formal harness uses one rising edge and arbitrary inputs. Its monitor
reassembles addresses independently, checks the read and write boundaries,
and covers reset, revocation, stalls, malformed direction and faults.

[Handoff.v](../formal/theories/Handoff.v) proves properties of every event
sequence in one generation. These include unique commit and start,
monotonic revocation, trap behavior and necessary history for publication.
[guard.py](../formal/scripts/guard.py) packs the phase table evaluated by
Rocq. `make rocq-guard` compares the exact header and proves the result of
every valid packed lookup and every unused-state entry. The serializer proof below covers the running packet engine.

[Transactions.v](../formal/theories/Transactions.v) proves the byte order
of arbitrary 32-bit slot addresses and 64-bit values, packet conservation,
atomic application with wait, fault and reset events, and the immutability
of the input interval. It models one pending write at a time. [GuardPort.v](../formal/theories/GuardPort.v) defines the register
equations between the byte bus and the record port. The following proofs
connect these equations to the running macro.

* `PacketState.boundary` and `Serializer.refine` prove that commands,
  little-endian payloads, faults and events agree on every accepted edge.
* `GuardTrace.powered` covers any finite service schedule, including
  partial writes and arbitrarily many waits. `GuardTrace.no_deadlock`
  guarantees the same answer once the number of ready opportunities
  reaches the number of steps of a terminating run.
* `FailStop.compare` identifies the prefix and address of a request refused
  by the guard. `GuardSystem.fault` distinguishes a guard denial from
  a failure of the host mailbox for a prepared invocation.
* `GuardSystem.candidate` and `GuardSystem.publish` use the pinned ASIC
  trace and the serializer to establish the meaning of checked loader
  decisions and subsequent calls. Store installation, the choice of
  permitted exports and host effects are contracts of the service.
  A hardware implementation of that service and the FPGA bitstream
  remain outside these proofs.

## Netlist check

Run `make rocq-fpga` to check the [exact AIGER circuit](../formal/guard/README.md),
the physical ASIC interface and the receipt-driven sequence of invocations.
In this configuration, bind `prepare_ok` to a successful
[`--checked-boot` verification](../formal/checker/README.md), and
`has_start` to the checked module. The supervisor must stop issuing calls
after status 10 and revoke the seal before reinitialization. The guard
alone cannot distinguish a mailbox refusal from a transport failure.

## Finite budgets

`make rocq-watchdog` proves a supervisor policy for every bounded candidate
and synchronized catalog, including prefixes that end inside a packet.
The host controls the clock budget and the seal. On timeout, drop the seal
**before the next rising edge**. Even with ready asserted, no request
or publication can take effect on that edge. Start a fresh generation
with a cold reset. Writes the store has already accepted during start
or invocation remain effective.

`Watchdog.candidate` binds the two circuits, their stored state and
the preserved input bytes to five results. A certified result carries
the receipt, the reduction of the fixed boot program and the exact
Wasm outcome. The remaining cases are a timeout, an access denial,
stack exhaustion and a discrepancy between the producer and checker.
All four prevent handoff. `Deadline.cut` gives both clock bounds for
any proved producer execution. With a ready store the empty module
times out below 62,297 active clocks and succeeds at that bound.
This count includes the terminal sample and excludes the reset gap.
The deadline proof permits a timeout. It leaves open a worst-case
bound for successful execution of the compiled validator.

`make guard-test` exercises every byte of a wide read and write and a
cut immediately before and after a start function writes shared memory.
`make guard-cert-test` connects the extracted checker to the same
guarded RTL and injects a corrupted journal before handoff. These
simulation drivers enforce the budget off chip. The synthesized guard
implements seal revocation. It has no free-running watchdog counter.
