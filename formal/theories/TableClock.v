(* SPDX-License-Identifier: Apache-2.0 *)
(* All paths from a selector through the null and signature checks.
   An out-of-bounds index never issues a read from the table. *)
From Sable Require Export CallPrefix.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module TableClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition table := B.read Table B.word 7 Lookup.
  Definition types := Logic.seqp [put Aux B.word;put Y Logic.x;B.read Types B.idx 3 CheckType].
  Lemma fault rom mut snap s base vs n u b ph f :
    P.pending rom mut snap s base vs n u b ph -> M.free ph ->
    M.row u (execute (B.trap f) u pins) -> f<256 ->
    trapped rom mut snap s (n+1) f.
  Proof.
    intros [T O S _ _ _ _ _] [_ [G H]] J F. exists (step u). split.
    - exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S G H))).
    - M.fields J. exact (N.mod_small _ _ F).
  Qed.
  Lemma check_index s i len :
    ordinary s -> s State=number Indirect ->
    field 0 32 (s Data)=i -> field 32 32 (s Y)=len ->
    M.row s (execute (if i <? len then table else B.trap 6) s pins).
  Proof.
    intros O S X Y0 r V D. rewrite (M.phase _ _ O S ltac:(M.free_state) r V D).
    change (Cycle.controller (number Indirect)) with
      (either (cmp false cGe B.word (cut 32 32 Logic.y)) (B.trap 6) table).
    unfold execute. rewrite Cycle.if_run.
    change (compute (cmp false cGe B.word (cut 32 32 Logic.y)) s pins)
      with (flag (negb (field 0 32 (s Data) <? field 32 32 (s Y)))).
    now rewrite X,Y0,truth_flag;destruct (i <? len).
  Qed.
  Lemma check_null s fn :
    ordinary s -> s State=number Lookup -> field 0 32 (s Data)=fn ->
    M.row s (execute (if fn =? R.null then B.trap 6 else types) s pins).
  Proof.
    intros O S X r V D. rewrite (M.phase _ _ O S ltac:(M.free_state) r V D).
    change (Cycle.controller (number Lookup)) with (either (Logic.full B.word) (B.trap 6) types).
    unfold execute. rewrite Cycle.if_run.
    change (compute (Logic.full B.word) s pins) with (flag (field 0 32 (s Data) =? R.null)).
    now rewrite X,truth_flag;destruct (fn =? R.null).
  Qed.
  Lemma check_type s actual requested :
    ordinary s -> s State=number CheckType -> field 32 32 (s Y)=actual ->
    field 0 32 (s Data)=requested ->
    M.row s (execute (if actual =? requested then Logic.goto Call else B.trap 7) s pins).
  Proof.
    intros O S X Y0 r V D. rewrite (M.phase _ _ O S ltac:(M.free_state) r V D).
    change (Cycle.controller (number CheckType)) with
      (either (nes (cut 32 32 Logic.y) B.word) (B.trap 7) (Logic.goto Call)).
    unfold execute. rewrite Cycle.if_run.
    change (compute (nes (cut 32 32 Logic.y) B.word) s pins)
      with (flag (negb (field 32 32 (s Y) =? field 0 32 (s Data)))).
    now rewrite X,Y0,truth_flag;destruct (actual =? requested).
  Qed.
  Lemma index rom mut snap s base vs n u b i len :
    P.pending rom mut snap s base vs n u b Indirect ->
    field 0 32 (u Data)=i -> field 32 32 (u Y)=len ->
    if i <? len then
      forall word, M.entry snap Table i word ->
      exists t,P.pending rom mut snap s base vs (n+14) t b Lookup /\
        t Data=word /\ t Aux=u Aux
    else trapped rom mut snap s (n+1) 6.
  Proof.
    intros Q D F. pose proof (check_index _ _ _ (P.normal _ _ _ _ _ _ _ _ _ _ Q)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) D F) as J.
    destruct (i <? len);[|exact (fault _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state) J eq_refl)].
    intros word E.
    destruct (CallPrefix.read _ _ _ _ _ _ _ _ _ _ Table _ _ Lookup Q
      ltac:(M.free_state) eq_refl E ltac:(unfold launched;M.fields J;exact D)
      ltac:(stable_row J)) as [T R0].
    exists (StackPort.loaded u word). split;[exact T|]. split;[exact R0|].
    change (step u Aux=u Aux). M.fields J.
  Qed.

  Definition checked rom mut snap s base vs n b fn actual requested :=
    if actual =? requested then
      exists t,P.pending rom mut snap s base vs (n+14+1) t b Call /\ t Aux=fn
    else trapped rom mut snap s (n+14+1) 7.
  Theorem lookup rom mut snap s base vs n u b fn actual :
    P.pending rom mut snap s base vs n u b Lookup ->
    u Data=R.pair fn actual -> fn<2^32 -> actual<2^32 ->
    if fn =? R.null then trapped rom mut snap s (n+1) 6
    else forall requested,M.entry snap Types (u Aux) requested ->
      checked rom mut snap s base vs n b fn actual requested.
  Proof.
    intros Q D F A. destruct (R.split_pair _ _ F A) as [V W]. rewrite <-D in V,W.
    pose proof (check_null _ _ (P.normal _ _ _ _ _ _ _ _ _ _ Q)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) V) as J.
    destruct (fn =? R.null);[exact (fault _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state) J eq_refl)|].
    intros requested E.
    destruct (CallPrefix.read _ _ _ _ _ _ _ _ _ _ Types _ _ CheckType Q ltac:(M.free_state)
      eq_refl E ltac:(unfold launched;M.fields J) ltac:(stable_row J)) as [T R0].
    set (t:=StackPort.loaded u requested) in *.
    assert (B0:field 0 32 (t Data)=requested) by (rewrite R0;apply R.small;exact (proj2 E)).
    assert (B1:field 32 32 (t Y)=actual).
    { change (field 32 32 (step u Y)=actual). rewrite J by (try discriminate;reflexivity). exact W. }
    pose proof (check_type _ _ _ (P.normal _ _ _ _ _ _ _ _ _ _ T)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ T) B1 B0) as K.
    unfold checked. destruct (actual =? requested);
      [|exact (fault _ _ _ _ _ _ _ _ _ _ _ T ltac:(M.free_state) K eq_refl)].
    exists (step t). split.
    - apply (once _ _ _ _ _ _ _ _ _ _ _ T ltac:(M.free_state));[M.fields K|stable_row K].
    - rewrite K by (try discriminate;reflexivity). change (step u Aux=fn).
      rewrite J by (try discriminate;reflexivity). exact V.
  Qed.
End TableClock.
