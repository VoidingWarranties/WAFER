(* SPDX-License-Identifier: Apache-2.0 *)
(* The release stream, the cell models, the digital traces and the
   instruction-level simulation refer to exactly one powered circuit.
   Connectivity and switch contracts do not prove analog timing. *)
From WAFER Require Export Silicon External.
From Coq Require Import List NArith.
Module SiliconExecution.
  Import PowerModel World.
  Local Opaque circuit description Sequential.tick Sequential.stream Processor.gate_step
    LayoutInstance.macro DeviceInstance.defs DeviceInstance.file LayoutInstance.connectivity.
  Definition physical :=
    Exact.spells description 0%uint63
      (List.concat (Exact.listing SkyCells.lib description)) (Format.size description) /\
    Structure.check SkyCells.lib description = true /\
    Exact.spells DeviceInstance.file 0%uint63
      (List.concat (Spice.encoded (Spice.lines DeviceInstance.file))) (Format.size DeviceInstance.file) /\
    LayoutInstance.connectivity /\
    forall (q:Valuation.t) (p:Processor.inputs) ps, Bits.single (p RstN) = false ->
      Sequential.stream circuit (Sequential.tick circuit q p) ps =
        map Cut.sample (Processor.trace Processor.gate_step (lower_r Sequential.cleared) ps).
  Definition pins q reset := GateDialogue.history circuit (Sequential.tick circuit q reset).
  Theorem checked : physical.
  Proof. exact Silicon.macro. Qed.
  Section Invocations.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Theorem local p r st m args addr :
      @Initial.ready hf false p st m args addr r ->
      physical /\ forall (q:Valuation.t) (reset:Processor.inputs),Bits.single (reset RstN)=false ->
        Behavior.closed h x p r (pins q reset) st m args addr.
    Proof.
      intro T. split;[exact checked|].
      exact (Behavior.local h x _ _ _ _ _ _ circuit T Routed.ground PowerInstance.edge).
    Qed.
    Theorem hosted p r st m args addr run trap :
      @Initial.ready hf true p st m args addr r ->
      External.contract h p run trap ->
      physical /\ forall (q:Valuation.t) (reset:Processor.inputs),Bits.single (reset RstN)=false ->
        Behavior.refines h (Mailbox.external (rom p) (mut p) run) Mailbox.wrap true p r
          (pins q reset) x st m (Initial.begin_at args addr).
    Proof.
      intros T A. split;[exact checked|].
      exact (External.pins h p run trap r circuit x _ _ _ _ Routed.ground PowerInstance.edge A T).
    Qed.
  End Invocations.
End SiliconExecution.
