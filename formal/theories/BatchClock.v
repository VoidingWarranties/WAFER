(* SPDX-License-Identifier: Apache-2.0 *)
(* A shared evaluator for concretely running long boot programs in
   the kernel. The clock proof is independent of the boot image. *)
From WAFER Require Export BatchLogic PhysicalState.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Words Mirror.
Module BatchClock.
  Local Open Scope N_scope.
  Local Opaque Mirror.put Mirror.both Mirror.either Mirror.skip Mirror.reset Mirror.mux.
  Lemma interface : Batch.slow BatchLogic.Bus.pins=Logic.Bus.pins.
  Proof. reflexivity. Qed.
  Lemma schedule : Batch.slow BatchLogic.update=Logic.update.
  Proof.
    lazy beta iota zeta delta -[Mirror.put Mirror.both Mirror.either Mirror.skip Mirror.reset Mirror.lit Mirror.rd Mirror.pin Mirror.cmp
      Mirror.inv Mirror.band Mirror.bor Mirror.bxor Mirror.cat Mirror.eqs Mirror.nes
      Mirror.plus Mirror.minus Mirror.cut Mirror.mux number width].
    reflexivity.
  Qed.
  Definition observe s :=
    PhysicalState.outputs (Batch.apply_to BatchLogic.Bus.pins s PhysicalState.no_inputs s).
  Theorem pads s:observe s=PhysicalState.observe s.
  Proof.
    unfold observe,PhysicalState.observe,PhysicalState.outputs.
    rewrite !Batch.same,interface. reflexivity.
  Qed.
  Definition tick s p:=PhysicalState.clear (Batch.apply_to BatchLogic.update s (sampled p) s).
  Theorem next s p:tick s p=PhysicalState.tick s p.
  Proof.
    unfold tick,PhysicalState.tick. apply PhysicalState.same. intros r E.
    rewrite Batch.same,schedule,Clock.select. unfold Clock.step,Logic.program. now rewrite E.
  Qed.
End BatchClock.
