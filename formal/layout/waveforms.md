# From switch traces to pad dialogues

Run `make rocq-metal` with the [locked toolchain](../README.md) and the
[release PDK](../release/README.md). This target unpacks the pinned GDS
and powered netlist, reconstructs the checks and replays the proof in
`coqchk`. It writes `metal-assumptions.log` and `metal-replay.log` under
`build/rocq/`. [MetalAudit](../theories/MetalAudit.v) lists the 55
declarations whose assumptions the target checks.
The [reviewed list](assumptions.txt) contains 42 Coq array and
63-bit integer primitives and specifications. This layer does not use
classical logic or functional extensionality. The full Wasm development
has its own, larger inventory.

## The statement

[MetalProof.routed](../theories/MetalProof.v) exhibits a floorplan read
from the released GDS. For every contact relation within the checker's
bounds, every initial register valuation and every finite list of
input samples, the physical interval has exactly the pad dialogue
of the powered circuit. The next values of the register cut agree
pointwise. The converse gives an interval for those observations.
Auxiliary internal node charge and the high-phase data need not be unique.

An interval includes an actual low-phase sample before each rising
edge. Its observations have three bytes in the same order as the external
store interface. The first sample can precede reset. The
[reset theorem](../theories/MacroHistory.v) removes that sample.
[MacroRun.join](../theories/MacroRun.v) lets two adjacent intervals
with matching register values be realized as a single interval.
The new witness can choose different hidden charge. Individual storage
cells carry their final charge into the next pulse throughout that witness.

## What gets checked

1. **Recover the physical scene.** The [hierarchical checker](README.md)
   verifies leaf device extraction, top-level routing and the via and
   abutment rules. [RouteSeal](../theories/RouteSeal.v) compares the
   ordered and source-order cell dictionaries both ways. A tag-zero
   assignment joins two names of one component. The checks include the
   alias targets on the output buses.
2. **Locate every real instance.** [PlacementTrace](../theories/PlacementTrace.v)
   proves that setting the placement bit requires a parsed GDS instance.
   The rectangles placed by that instance persist through subsequent
   parsing. [RouteScene.extracted](../theories/RouteScene.v) associates
   the record, the identical library body, the selected transistor
   network and the exposed electrode rectangles. [PinMap](../theories/PinMap.v)
   checks the mapping from the switch model's supply, argument and
   output indices to terminal numbers. Each local input count is at most
   six. The pad check covers all 45 logical ports, with 13 physical
   shapes for each supply and one for each signal.
3. **Attach a voltage to each component.** For a Boolean component
   valuation, [Potential](../theories/Potential.v) shows that every
   metal piece reaches a labelled terminal, all possible choices agree
   and contact paths preserve the value. This argument quantifies over
   the allowed contact interpretations. [WireLevels](../theories/WireLevels.v)
   lifts every settled assignment to component labels without distinguishing
   shorted aliases. Electrical uniqueness at internal nodes which carry
   no observed signal is outside the claim.
4. **Check switching and clock distribution.** [SwitchMacro.trace](../theories/SwitchMacro.v)
   requires the [switch contracts](../devices/README.md) on the actual
   placed networks. Combinational samples come from settling the devices.
   Flip-flops use a sequence of capture and retention steps.
   [ClockTree](../theories/ClockTree.v) follows non-inverting buffers from
   the clock pad. Each flip-flop sees a low and a high signal, and its
   D input is separate from the clock tree. During the high phase only
   the clock distribution and supplies are constrained globally. Each
   storage element tolerates arbitrary changes of D after capture.
5. **Compare observations.** [SignalOrder](../theories/SignalOrder.v)
   checks an evaluation order and proves its existence and agreement
   with all assignments satisfying the local equations, on cell wires
   and observable endpoints. [SignalTrace](../theories/SignalTrace.v)
   extends this result over time. [PadSample](../theories/PadSample.v)
   uses metal terminals for all three output buses. [CutState](../theories/CutState.v)
   reads the D wires to recover the post-state, including the ground
   value of unused cut slots. The store observes none of these internal
   register values.

## Electrical boundary

The [contact and layer model](README.md#physical-assumptions) and
[settling contracts](../devices/README.md) matter. They assume correct
power, valid input levels, a clean pulse on every clock branch, adequate
time for data and clocks to settle, and the stated separation of delay
classes inside the latches. The proof assigns no nanosecond duration to a
switch round. It does not derive clock skew, glitch freedom, metastability
rates, leakage, parasitic effects or fabrication yield. Use the separate
signoff reports to review physical timing and the Tiny Tapeout checks.
