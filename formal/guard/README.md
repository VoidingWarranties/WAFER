# Checked external store interface

Run `make rocq-fpga` in the [pinned proof environment](../README.md).
Use Yosys 0.52 with the pinned ABC and set `PDK_ROOT` as for
[`rocq-release`](../release/README.md). This checks the routed ASIC
together with the unplaced synchronous guard netlist. The bitstream,
board wiring, RAM and supervisory service still need separate assurance.

## Hardware identity

[guard.ys](guard.ys) reads [the guard RTL](../../fpga/sable_guard.v)
and emits ASCII AIGER. [propose.py](propose.py) keeps one name from
each set of aliases and removes the free-form tool comment. All
inputs, outputs, gates, latches and literal numbers are unchanged.
The build compares this output byte for byte with [guard.aag](guard.aag).
Its 36,860 bytes have SHA-256
`1b390a646d6860befcbcec0a9e636ae10ddb7b662ce1fc27a461f91b70408427`.
A different spelling requires a new review and certificate.

[GuardFile](../theories/GuardFile.v) checks a canonical printer for
every byte including terminal names. [Aiger](../theories/Aiger.v)
defines least-significant-bit inversion, topological evaluation and
simultaneous latch updates. One evaluation represents a rising clock
edge. Each latch starts unconstrained. Synchronous sampling and
setup and hold at the interface are external assumptions.

| Interface | Size | Interpretation |
|---|---:|---|
| Inputs | 87 | Clock, control, core outputs and store responses |
| Latches | 180 | Phase, packet, response and completion registers |
| Outputs | 132 | Core controls, status and record requests |
| AND gates | 1,953 | Literal inversion is free in AIGER |

In the symbol table `flags[0]` connects to Verilog `flags[2]`, through
`flags[5]` at `flags[7]`. The low two bidirectional pins carry the
reply. The response register holds 56 bits after consuming the first
byte of a read. [GuardBus](../theories/GuardBus.v) proves the wiring in
both directions. No zero-valued initial state is assumed.

## Replay and composition

1. [BitNet](../theories/BitNet.v) and [GuardLogic](../theories/GuardLogic.v)
   build independent word equations. The word interpretation proves
   permissions with a 33-bit exclusive end address, the entire phase
   lookup table, packet assembly, waits, errors and reset.
2. [GuardCheck](../theories/GuardCheck.v) evaluates these equations
   and the AIGER file in the same verified Boolean algebra. It checks
   all 180 D inputs and 132 outputs. Of the 312 pairs, 50 match
   structurally. SMTCoq checks resolution evidence for the remaining
   262. Solver output alone cannot authorize a different circuit.
3. [GuardRun](../theories/GuardRun.v) closes the feedback loop from
   arbitrary power-up followed by reset. Its publication and revocation
   theorems use the actual publication pin. [GuardPhase](../theories/GuardPhase.v)
   proves two reset edges before each execution. A break in the seal
   immediately suppresses publication and requests.
4. [GuardStore](../theories/GuardStore.v) proves that the record request
   is independent of all response pins. The memory service observes
   a request only on an accepted transfer. [GuardFabric](../theories/GuardFabric.v)
   proves trace determinacy, existence for each finite schedule under
   the productive store contract, and completion given enough service.
   [GuardEvents](../theories/GuardEvents.v) reconstructs the transaction
   log and accepted clocks, including local denials.
5. [GuardEnd](../theories/GuardEnd.v) and
   [GuardSession](../theories/GuardSession.v) tie those observations to
   the pinned SKY130 macro and the checked boot receipt. The final
   publication and abort pins agree with the Wasm start outcome. The
   same physical guard state crosses successive calls. The core may
   start each reset interval in any state.

[Negative controls](../theories/GuardFaults.v) invert the reset, RX,
phase and request-valid signals, exchange two latch inputs, introduce a
cycle and omit the solver certificate. Each fails its designated check.

The [supervisor](../../fpga/guard.md) must maintain the seal, supply the
actual immutable inputs, check the receipt before approving a snapshot,
install it, stage only permitted invocations and implement the memory and
host contracts. The session theorem assumes no subsequent call after
status 10. A guest trap permits another call, a failed start does not.
Boot approval is conditional on a checked receipt. This theorem alone
does not establish termination of compiled loader bytecode.
