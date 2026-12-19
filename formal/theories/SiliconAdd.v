(* SPDX-License-Identifier: Apache-2.0 *)
(* The theorem on the exact routed instance and the concrete Wasm module
   share the same circuit object, its pin projection and initial conditions. *)
From Sable Require Export Silicon MacroAdd.
From Coq Require Import List NArith.
Module SiliconAdd.
  Import PowerModel FullAdd.
  Local Opaque io circuit description LayoutInstance.connectivity
    DeviceInstance.file Sequential.stream Sequential.tick Processor.gate_step.
  Theorem round_trip :
    Exact.spells description 0%uint63
      (List.concat (Exact.listing SkyCells.lib description)) (Format.size description) /\
    Structure.check SkyCells.lib description = true /\
    Exact.spells DeviceInstance.file 0%uint63
      (List.concat (Spice.encoded (Spice.lines DeviceInstance.file))) (Format.size DeviceInstance.file) /\
    LayoutInstance.connectivity /\
    (forall (q:Valuation.t) (p:Processor.inputs) ps, Bits.single (p RstN) = false ->
      Sequential.stream circuit (Sequential.tick circuit q p) ps =
        map Cut.sample (Processor.trace Processor.gate_step (lower_r Sequential.cleared) ps)) /\
    GateDialogue.exact io fuel init Peripheral.Idle result circuit /\
    Closed.status result = 0%N /\
    Closed.log result = events /\
    Snapshot.get (Closed.state result) 2 0 = Some 42%N /\
    SampleImage.correct (Snapshot.data (Closed.state result) 2 0).
  Proof.
    destruct Silicon.macro as [B [C [D [E F]]]].
    split; [exact B|]. split;[exact C|]. split; [exact D|].
    split; [exact E|]. split; [exact F|]. exact (proj2 (proj2 MacroAdd.round_trip)).
  Qed.
End SiliconAdd.
