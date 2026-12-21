(* SPDX-License-Identifier: Apache-2.0 *)
(* Use the actual address heap at the backend. Transfer all traffic
   through the guard without modifying either chip's pins or latches. *)
From WAFER Require Export TreeRead TreeCircuit TreeRamLink TreeInit.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeBoard.
  Local Open Scope N_scope.
  Local Opaque TreeImage.firmware TreeBoot.program Request.prepare TreeInit.start
    TreeArena.memory TreeBus.memory PowerModel.circuit Sequential.stream Sequential.tick.
  Local Notation t:=Handoff.Boot.
  Definition initial xs n ys:=(TreeBus.empty,TreeInit.start xs n ys).
  Definition observed xs n ys a:=TreeCircuit.observed xs n ys (TreeRead.project a).
  Section Attempt.
    Context (gc:TreeArena.policy) (xs:list N) (n:N) (ys:list N)
      (q:BitNet.frame) (rho:Valuation.t) (es:list TreeGuardStore.pulse).
    Local Notation m:=(TreeDelivery.start xs n ys).
    Local Notation a:=(initial xs n ys).
    Local Notation spec:=(TreeCircuit.connected xs n ys q rho es).
    Definition connected:=TreeGuardFabric.circuit (TreeArena.memory gc) a q
      PowerModel.circuit rho TreeGuardBus.reset es.
    Hypothesis V:TreeArena.relates (TreeInit.start xs n ys) (TreeImage.initial xs n ys).
    Lemma before:TreeArena.state a m.
    Proof. exact (conj eq_refl V). Qed.
    Lemma forward ps u b code:connected ps u b code ->
      spec ps u (TreeRead.project b) code.
    Proof.
      intro C. destruct (TreeRamLink.forward _ _ _ (TreeArena.implements gc)
        _ _ _ _ _ _ _ C _ before) as [w [K H]].
      now rewrite (TreeRead.recover _ _ H).
    Qed.
    Lemma reverse ps u w code:spec ps u w code ->
      exists b,connected ps u b code /\ TreeRead.project b=w.
    Proof.
      intro C. destruct (TreeRamLink.reverse _ _ _ (TreeArena.implements gc)
        _ _ _ _ _ _ _ C _ before) as [b [K H]].
      exists b. exact (conj K (TreeRead.recover _ _ H)).
    Qed.
    Hypothesis D:TreeGuardPhase.clean q t.
    Hypothesis B:Forall TreeGuardStore.bounded es.
    Theorem total:exists ps u b c,connected ps u b c.
    Proof.
      destruct (proj1 (TreeCircuit.behavior xs n ys q rho es D B)) as [ps [u [w [c C]]]].
      destruct (reverse _ _ _ _ C) as [b [K _]]. now exists ps,u,b,c.
    Qed.
    Theorem decode ps u b c:connected ps u b (Some c) ->
      TreeGuardLink.committed t u c /\ c=0 /\
      TreeStage.decision xs n ys (observed xs n ys b c).
    Proof.
      intro C. destruct (TreeCircuit.decode _ _ _ _ _ _ D B _ _ _ _
        (forward _ _ _ _ C)) as [E [Z [z [_ [_ [_ [_ H]]]]]]].
      exact (conj E (conj Z H)).
    Qed.
    Definition produced v:=exists ps u b c,connected ps u b (Some c) /\
      observed xs n ys b c=v.
    Theorem same v:produced v <-> TreeCircuit.produced xs n ys q rho es v.
    Proof.
      split.
      - intros [ps [u [b [c [K L]]]]]. exists ps,u,(TreeRead.project b),c.
        exact (conj (forward _ _ _ _ K) L).
      - intros [ps [u [w [c [K L]]]]]. destruct (reverse _ _ _ _ K) as [b [C H]].
        exists ps,u,b,c. split;[exact C|]. unfold observed. now rewrite H.
    Qed.
  End Attempt.
  Theorem finish xs n ys:
    TreeArena.relates (TreeInit.start xs n ys) (TreeImage.initial xs n ys) ->
    exists count,forall gc q rho es,TreeGuardPhase.clean q t ->
      Forall TreeGuardStore.bounded es ->
      (TreeDelivery.cycles count<=TreeGuardTrace.turns (map TreeGuardStore.noise es))%nat ->
      (forall v,produced gc xs n ys q rho es v <-> TreeStage.decision xs n ys v) /\
      (exists ps u b,connected gc xs n ys q rho es ps u b (Some 0)) /\
      (forall ps u b code,connected gc xs n ys q rho es ps u b code ->
        code=Some 0 /\ TreeStage.decision xs n ys (observed xs n ys b 0)).
  Proof.
    intro V. destruct (TreeCircuit.finish xs n ys) as [i H].
    exists i. intros gc q rho es D B N. destruct (H _ rho _ D B N) as [K L].
    split;[intro v;rewrite (same _ _ _ _ _ _ _ V);apply K|].
    assert (P:forall ps u b code,connected gc xs n ys q rho es ps u b code ->
      code=Some 0 /\ TreeStage.decision xs n ys (observed xs n ys b 0)).
    { intros ps u b c C. exact (L _ _ _ _ (forward _ _ _ _ _ _ _ V _ _ _ _ C)). }
    split;[|exact P]. destruct (total gc _ _ _ _ rho _ V D B) as [ps [u [b [c C]]]].
    exists ps,u,b. now rewrite <-(proj1 (P _ _ _ _ C)).
  Qed.
End TreeBoard.
