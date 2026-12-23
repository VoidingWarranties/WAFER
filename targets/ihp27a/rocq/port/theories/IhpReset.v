(* SPDX-License-Identifier: Apache-2.0 *)
(* DFRBPQ has an asynchronous clear in addition to CLK and D. Verify
   that every such pin is driven directly by a real tie-high cell and
   derive its level from the extracted switch contract in both phases. *)
From WAFER Require Export ClockTree.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module IhpReset.
  Import PlanRows RouteSeal Format SignalOrder ClockTree.
  Local Open Scope uint63_scope.
  Definition pin r := nth 2 (args (item r)) 0.
  Definition tie r :=
    negb (tag r =? 0) &&
    equal (cellname (master_of r)) (ascii "sg13cmos5l_tiehi") &&
    match behavior (item r),args (item r) with
    | Combinational [[]],[] => true
    | _,_ => false
    end.
  Definition record_tie (a:PArray.array bool) r :=
    if tie r then PArray.set a (target r) true else a.
  Definition seed := PArray.make actual false.
  Definition ties := fold_left record_tie plan seed.
  Definition supplied (a:PArray.array bool) r :=
    match behavior (item r) with
    | Rising => Nat.eqb (length (args (item r))) 3 && PArray.get a (pin r)
    | _ => true
    end.
  Theorem verified : forallb (supplied ties) plan = true.
  Proof. vm_compute. reflexivity. Qed.
  Example missing : forallb (supplied seed) plan = false.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque plan actual master_of.
  Lemma marked rs a : incl rs plan ->
    (forall i, PArray.get a i = true -> exists t, In t plan /\ tie t = true /\ target t = i) ->
    forall i, PArray.get (fold_left record_tie rs a) i = true ->
      exists t, In t plan /\ tie t = true /\ target t = i.
  Proof.
    revert a. induction rs as [|r rs IH]; intros a I A; [exact A|].
    cbn [fold_left]. apply IH; [intros t U; apply I; now right|].
    intro i. unfold record_tie. destruct (tie r) eqn:E; [|apply A].
    destruct (Uint63.eq_dec (target r) i) as [K|N].
    - intros _. exists r. split; [apply I; now left|auto].
    - rewrite PArray.get_set_other by exact N. apply A.
  Qed.
  Theorem driver r : In r plan -> behavior (item r) = Rising ->
    length (args (item r)) = 3%nat /\
    exists t, In t plan /\ tie t = true /\ target t = pin r.
  Proof.
    intros I B. pose proof (proj1 (forallb_forall _ _) verified _ I) as H.
    unfold supplied in H. rewrite B in H. apply andb_true_iff in H as [N P].
    split; [now apply Nat.eqb_eq|].
    refine (marked plan seed (incl_refl _) _ _ P).
    intros i. unfold seed. rewrite PArray.get_make. discriminate.
  Qed.
  Lemma kind r : tie r = true ->
    (tag r =? 0) = false /\ behavior (item r) = Combinational [[]].
  Proof.
    unfold tie. rewrite !andb_true_iff,negb_true_iff. intros [[K _] H].
    split; [exact K|].
    destruct (behavior (item r)) as [| | |[|[|x xs] [|a bs]]]; try discriminate.
    reflexivity.
  Qed.
  Local Opaque PlacedLibrary.at_index.
  Lemma stable r (s:levels) : s 0 = false -> In r plan -> tie r = true ->
    (level r s <-> s (target r) = true).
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
  Definition settled s := forall t, In t plan -> tie t = true -> level t s.
  Lemma low q ps ss s : WaveCircuit.powered q ps ss -> In s ss -> settled s.
  Proof.
    intros [D H] S r I B. destruct (kind _ B) as [K E].
    pose proof (proj1 (Forall_forall _ _) H _ I) as X.
    destruct (WaveCircuit.selected _ I K) as [v [V _]].
    unfold level. rewrite V. cbv beta in X. unfold WaveCircuit.active in X.
    rewrite K,V in X. unfold CellSamples.actual in X. rewrite E in X.
    exact (proj1 (Forall_forall _ _) X _ S).
  Qed.
  Theorem inactive (s:levels) r : s 0 = false -> settled s -> In r plan ->
    behavior (item r) = Rising -> s (pin r) = true.
  Proof.
    intros G L I B. destruct (driver _ I B) as [_ [t [T [K E]]]].
    rewrite <- E. exact (proj1 (stable _ _ G T K) (L _ T K)).
  Qed.
End IhpReset.
