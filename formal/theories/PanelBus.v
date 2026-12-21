(* SPDX-License-Identifier: Apache-2.0 *)
(* Port-independent call and return at the physical boundary. There is
   no premise about a successful transfer, a completed start, or the
   value of any of the guard's status bits. *)
From WAFER Require Export Panel.
From Coq Require Import List NArith Bool.
Import ListNotations TreeBench TreeBenchCalls.
Module PanelBus.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    TreeGuardEvents.trace GateDialogue.history PowerModel.circuit Sequential.tick.
  Section Layout.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context {Y:Type} (io:Peripheral.port Y).
    Definition transfer m s ds (z:Closed.result Y) u l:=
      chip u=fold_left tick (Panel.stimuli l) (chip s) /\
      Panel.blocks floor R io m s ds (Panel.stimuli l) (Panel.dialogue l)
        (board u) (Closed.state z) (Some (Closed.status z)) /\
      TreeGuardEvents.trace io (board s) m ds (Panel.dialogue l)=Some z.
    Definition edge m q a ds z u l:=exists k h,
      Panel.commands floor R q (Panel.rest a) k (active q a) /\
      transfer m (active q a) ds z u h /\ l=Panel.plus k h.
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Local Notation physical:=(Panel.physical floor R).
    Lemma at_end s l u:chip u=fold_left tick (Panel.stimuli l) (chip s) ->
      Panel.advance s (Panel.stimuli l) (board u)=u.
    Proof. intros E. unfold Panel.advance. rewrite <-E. now destruct u. Qed.
    Theorem contiguous m q a ds z u l:edge m q a ds z u l -> physical q l u.
    Proof.
      intros [k [[ps h] [P [[E [[W _] _]] ->]]]].
      rewrite (at_end _ _ _ E) in W.
      exact (Panel.join _ _ B H _ _ _ _ _ (Panel.readout _ _ B H _ _ _ _ P) W).
    Qed.
    Lemma run m q a ds z u l:edge m q a ds z u l -> play io m (active q a) ds z u.
    Proof.
      intros [k [[ps h] [_ [[E [[W T] K]] _]]]].
      pose proof (proj1 (proj1 (Panel.edge _ _ B H _ _ _) W)) as X.
      cbn [Panel.dialogue Panel.stimuli] in X,T,K. rewrite X in T,K.
      exists ps. exact (conj T (conj K E)).
    Qed.
    Lemma make m q a ds z u:interlock q a -> play io m (active q a) ds z u ->
      exists l,edge m q a ds z u l.
    Proof.
      intros Q [ps [T [K E]]]. destruct (Panel.launch _ _ B H _ _ Q) as [k W].
      set (h:=Panel.Log ps (GateDialogue.history PowerModel.circuit (chip (active q a)) ps)).
      exists (Panel.plus k h),k,h. split;[exact W|]. split;[|reflexivity].
      split;[exact E|]. split;[|exact K]. split;[|exact T].
      apply (Panel.edge _ _ B H). exact (conj eq_refl (fun _=>eq_refl)).
    Qed.
  End Layout.
End PanelBus.
