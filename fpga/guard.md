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

A request has `req_header`, `req_addr` and `req_data` with the
[byte protocol's](../docs/bus.md) fields. The low data bits hold the
little-endian payload. A transfer occurs on a rising edge with
`req_valid && req_ready`. If `req_fault` is set on that edge, report the
fault and suppress **all** side effects. The guard forwards a write only
on the last payload beat. It fetches the entire `resp_data` word on the
first read payload beat, then shifts the rest out internally. Response
data and fault are ignored during waits. The backing store must enforce
per-object bounds, global mutability, mailbox identity and sparse memory
semantics. Keep guest objects disjoint from private boot storage even
when their numeric addresses coincide.

## Checks and limits

```sh
make guard-test guard-formal guard-negative guard-synth
make rocq-guard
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
every valid packed lookup and every unused-state entry. The full RTL input
classifier and bit indexing still require a separate refinement proof.

[Transactions.v](../formal/theories/Transactions.v) proves the byte order
of arbitrary 32-bit slot addresses and 64-bit values, packet conservation,
atomic application with wait, fault and reset events, and the immutability
of the input interval. It models one pending write at a time. The Rocq
proofs and HDL induction are complementary evidence. The entire external
store, the operation of the host and the FPGA bitstream are outside these
proofs.
