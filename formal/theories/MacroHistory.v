(* SPDX-License-Identifier: Apache-2.0 *)
(* Exact dialogue after the reset sample, for both directions of a
   peripheral refinement. The first sample is taken before reset. *)
From WAFER Require Export PadSample.
From Coq Require Import List Bool ZArith Uint63.
Import ListNotations Contact Connectivity.
Module MacroHistory.
  Import PowerModel PadSample.
  Local Opaque circuit Sequential.stream Sequential.tick.
  Definition history b R q p ps h:=exists v vs hs results,
    SwitchMacro.trace b q (p::ps) (v::vs) hs /\
    Forall2 (input b R) (p::ps) (v::vs) /\ Forall2 (output b R) vs results /\
    h=List.combine ps results.
  Definition equivalent b R:=
    forall q p ps h,history b R q p ps h <->
      h=GateDialogue.history circuit (Sequential.tick circuit q p) ps.
  Lemma after b q p ps v vs hs:RouteScene.read b ->
    SwitchMacro.trace b q (p::ps) (v::vs) hs ->
    map (bus b) vs=map GateDialogue.decode
      (Sequential.stream circuit (Sequential.tick circuit q p) ps).
  Proof.
    intros B T. exact (f_equal (@tl _) (observe _ _ _ _ _ B T)).
  Qed.
  Theorem exactly b R:RouteScene.read b -> interpretation R -> equivalent b R.
  Proof.
    intros B H q p ps h. split.
    - intros [v [vs [hs [rs [T [_ [U E]]]]]]]. subst h.
      pose proof (proj1 (receive _ B _ H _ _) U) as W. rewrite <-W.
      unfold GateDialogue.history. rewrite (after _ _ _ _ _ _ _ B T). reflexivity.
    - intro E. destruct (SwitchMacro.total _ B q (p::ps)) as [[|v vs] [hs T]].
      + pose proof (SignalTrace.length_ok _ _ (proj1 T)) as L. discriminate L.
      + exists v,vs,hs,(map (bus b) vs). split;[exact T|].
        split;[exact (feed _ B _ H _ _ (proj1 T))|]. split.
        * exact (proj2 (receive _ B _ H _ _) eq_refl).
        * rewrite (after _ _ _ _ _ _ _ B T). exact E.
  Qed.
End MacroHistory.
