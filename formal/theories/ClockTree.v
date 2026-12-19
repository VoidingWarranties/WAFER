(* SPDX-License-Identifier: Apache-2.0 *)
(* A clock phase includes settling every clock buffer in the extracted
   network. The result does not depend on the states of the other nets. *)
From Sable Require Export ClockIndex WaveCircuit.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations CellLogic.
Module ClockTree.
  Import ClockIndex PlanRows RouteSeal SignalOrder Format.
  Local Open Scope uint63_scope.
  Definition marked i:=PArray.get tree i=true.
  Inductive chain (rs:list row):int->Prop:=
    | root:chain rs 2
    | extend r:In r rs -> buffer r=true -> chain rs (source r) -> chain rs (target r).
  Local Notation branch:=(chain plan).
  Local Opaque plan.
  Lemma extend_fold rs a:incl rs plan ->
    (forall i,PArray.get a i=true -> branch i) ->
    forall i,PArray.get (fold_left feed rs a) i=true -> branch i.
  Proof.
    revert a. induction rs as [|r rs IH];intros a I B;[exact B|].
    cbn [fold_left]. refine (IH (feed a r) (fun x X=>I x (or_intror X)) _).
    intro i. unfold feed. destruct (buffer r && _) eqn:T;[|apply B].
    apply andb_true_iff in T as [U S].
    destruct (Uint63.eq_dec (target r) i) as [<-|N].
    - intros _. exact (extend plan r (I r (or_introl eq_refl)) U (B _ S)).
    - rewrite PArray.get_set_other by exact N. apply B.
  Qed.
  Lemma tracked i:marked i -> branch i.
  Proof.
    unfold marked,tree. refine (extend_fold plan seed (incl_refl _) _ i).
    intros j. unfold seed. destruct (Uint63.eq_dec 2 j) as [<-|N];[intros _;constructor|].
    rewrite PArray.get_set_other by exact N. rewrite PArray.get_make. discriminate.
  Qed.
  Local Opaque tree.
  Lemma two:marked 2.
  Proof.
    exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) ClockIndex.verified)))).
  Qed.
  Lemma external i:(i <? first)=true -> PArray.get tree i=(i=?2).
  Proof.
    intro L. pose proof (proj2 (proj1 (andb_true_iff _ _)
      (proj1 (proj1 (andb_true_iff _ _) ClockIndex.verified)))) as H.
    exact (proj1 (Bool.eqb_true_iff _ _) (proj1 (forallb_forall _ _) H _ (RouteIndex.range _ _ L))).
  Qed.
  Lemma route r:In r plan -> supplies tree r=true /\ connected tree r=true.
  Proof.
    intro I. exact (proj1 (andb_true_iff _ _)
      (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _) ClockIndex.verified)) _ I)).
  Qed.
  Lemma passed r:In r plan -> buffer r=true ->
    PArray.get tree (source r)=PArray.get tree (target r).
  Proof.
    intros I B. pose proof (proj2 (route _ I)) as H. unfold connected in H. rewrite B in H.
    exact (proj1 (Bool.eqb_true_iff _ _) H).
  Qed.
  Lemma marked_branch i:branch i -> marked i.
  Proof.
    induction 1 as [|r I B _ H];[exact two|]. unfold marked. now rewrite <- (passed r I B).
  Qed.
  Lemma clock_pin r:In r plan -> behavior (item r)=Rising ->
    branch (source r) /\ ~branch (nth 1 (args (item r)) 0).
  Proof.
    intros I B. pose proof (proj1 (route _ I)) as H. unfold supplies in H. rewrite B in H.
    apply andb_true_iff in H as [X Y]. split;[exact (tracked _ X)|].
    intro T. pose proof (marked_branch _ T) as J. unfold marked in J. rewrite J in Y. discriminate Y.
  Qed.
  Lemma kind r:buffer r=true -> (tag r=?0)=false /\ behavior (item r)=Buffer.
  Proof.
    unfold buffer. rewrite andb_true_iff,negb_true_iff.
    intros [X E]. split;[exact X|]. destruct (behavior _);[discriminate E|reflexivity|discriminate E|discriminate E].
  Qed.
  Local Opaque PlacedLibrary.at_index.
  Definition level r s:=match PlacedLibrary.at_index (tag r) with
    | Some (_,v)=>CellSamples.rest (LeafSummary.silicon v) (item r) s
    | None=>False end.
  Definition phase (s:levels):=s 0=false /\
    forall r,In r plan -> buffer r=true -> marked (target r) -> level r s.
  Lemma follows r (s:levels):s 0=false -> In r plan -> buffer r=true ->
    (level r s <-> s (target r)=s (source r)).
  Proof.
    intros G I B. destruct (kind _ B) as [K E]. destruct (cell _ I K) as [_ [F L]].
    destruct (WaveCircuit.selected _ I K) as [v [V [R _]]].
    unfold level. rewrite V. destruct R as [_ [_ [_ [_ [_ [_ [_ M]]]]]]].
    unfold DeviceContracts.models in M. rewrite F,E,L in M.
    assert (N:behavior (item r)<>Rising) by (rewrite E;discriminate).
    assert (T:CellSamples.stable (LeafSummary.silicon v) (item r)).
    { unfold CellSamples.stable. rewrite E. exact M. }
    rewrite (CellSamples.static _ _ _ s N T G). unfold satisfies. rewrite E. reflexivity.
  Qed.
  Theorem distributes s:phase s -> forall i,branch i -> s i=s 2.
  Proof.
    intros [G T] i B. induction B as [|r I B X H];[reflexivity|].
    pose proof (marked_branch _ (extend plan r I B X)) as K.
    exact (eq_trans (proj1 (follows r s G I B) (T r I B K)) H).
  Qed.
  Definition change (s:levels) b:levels:=fun i=>if PArray.get tree i then b else s i.
  Lemma settles (s:levels) b:s 0=false ->
    phase (change s b) /\ change s b 2=b.
  Proof.
    intro G. assert (R:change s b 0=false).
    { unfold change. rewrite (external 0 eq_refl). exact G. }
    split.
    - split;[exact R|]. intros r I B D. apply (proj2 (follows _ _ R I B)).
      unfold change. unfold marked in D. rewrite (passed _ I B),D. reflexivity.
    - unfold change. pose proof two as E. unfold marked in E. rewrite E. reflexivity.
  Qed.
  Lemma low q ps ss s:WaveCircuit.powered q ps ss -> In s ss ->
    phase s /\ s 2=false.
  Proof.
    intros [D H] S. destruct (proj1 (Forall_forall _ _) (WaveCircuit.rails _ _ D) _ S) as [G C].
    split;[|exact C]. split;[exact G|].
    intros r I B _. destruct (kind _ B) as [K E].
    pose proof (proj1 (Forall_forall _ _) H _ I) as X.
    destruct (WaveCircuit.selected _ I K) as [v [V _]].
    unfold level. rewrite V. cbv beta in X. unfold WaveCircuit.active in X.
    rewrite K,V in X. unfold CellSamples.actual in X. rewrite E in X.
    exact (proj1 (Forall_forall _ _) X _ S).
  Qed.
  Theorem clock s:phase s -> forall r,In r plan -> behavior (item r)=Rising ->
    s (source r)=s 2 /\ ~branch (nth 1 (args (item r)) 0).
  Proof.
    intros P r I E. destruct (clock_pin _ I E) as [L D]. exact (conj (distributes _ P _ L) D).
  Qed.
End ClockTree.
