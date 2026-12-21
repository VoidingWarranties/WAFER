(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolve a depth to the function boundary or a live label, and prove
   that an out-of-range depth traps before issuing a record read. *)
From WAFER Require Export BranchTable.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix.
Module BranchJump.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module R:=Records.
  Module O:=OpenLabel.
  Definition depth (s:file) := s CP - s BP.
  Definition slot (s:file) j := s CP-1-j.
  Definition lookup := both (put CP L.target_slot)
    (B.read Control (Logic.pad 17 L.target_slot) 7 Label).
  Lemma dispatch s : ordinary s -> s State=number Branch -> s BP<=s CP ->
    M.row s (execute (if s Aux =? depth s then Logic.goto Return
      else if depth s <? s Aux then B.trap 8 else lookup) s pins).
  Proof.
    intros H S E r V D. rewrite (M.phase _ _ H S ltac:(M.free_state) r V D).
    change (Cycle.controller (number Branch)) with L.branch.
    unfold L.branch,execute. cbv zeta. rewrite !Cycle.if_run.
    change (truth (compute (eqs B.idx (Logic.pad 17 (minus B.cp B.bp))) s pins))
      with (truth (flag (s Aux =? clip 15 (modulus 15+s CP-s BP)))).
    change (truth (compute (cmp false cGt B.idx (Logic.pad 17 (minus B.cp B.bp))) s pins))
      with (truth (flag (clip 15 (modulus 15+s CP-s BP) <? s Aux))).
    rewrite (R.dec 15 _ _ (bound _ (proj1 H) CP) E),!truth_flag.
    unfold depth. destruct (s Aux =? s CP-s BP),(s CP-s BP <? s Aux);reflexivity.
  Qed.
  Lemma index s : backed s -> s Aux<depth s ->
    compute L.target_slot s pins=slot s (s Aux).
  Proof.
    intros H E. unfold depth in E. destruct (R.control s H) as [V F].
    change (clip 15 (modulus 15+compute (Logic.dec B.cp) s pins-field 0 15 (s Aux))=
      s CP-1-s Aux).
    rewrite (CloseLabel.leave _ H ltac:(lia)),R.small by (change (s Aux<32768);lia).
    apply R.dec;[change (s CP-1<32768)|];lia.
  Qed.
  Lemma depth_eq s t : Pop.context s t -> depth t=depth s.
  Proof. intros [X [_ [F _]]]. unfold depth. now rewrite X,F. Qed.
  Lemma returned rom mut snap s base vs n u b :
    P.pending rom mut snap s base vs n u b Branch ->
    s BP<=s CP -> u Aux=depth s ->
    P.pending rom mut snap s base vs (n+1) (step u) b Return.
  Proof.
    intros Q L X. pose proof (P.context _ _ _ _ _ _ _ _ _ _ Q) as F.
    rewrite <-(depth_eq _ _ F) in X.
    pose proof (dispatch _ (P.normal _ _ _ _ _ _ _ _ _ _ Q) (P.phase_is _ _ _ _ _ _ _ _ _ _ Q)
      ltac:(destruct F as [A [_ [B0 _]]];lia)) as J.
    rewrite X,N.eqb_refl in J. apply (once _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state));
      [M.fields J|stable_row J].
  Qed.
  Lemma forbidden rom mut snap s base vs n u b :
    P.pending rom mut snap s base vs n u b Branch ->
    s BP<=s CP -> depth s < u Aux ->
    trapped rom mut snap s (n+1) 8.
  Proof.
    intros [T H S _ F _ _ _] L X. rewrite <-(depth_eq _ _ F) in X.
    pose proof (dispatch _ H S ltac:(destruct F as [A [_ [B0 _]]];lia)) as J.
    rewrite (proj2 (N.eqb_neq (u Aux) (depth u)) ltac:(lia)),(proj2 (N.ltb_lt _ _) X) in J.
    exists (step u). split;[|M.fields J]. exact (join _ _ _ _ _ _ _ _ _ _ T
      (omit _ _ _ _ _ _ _ _ (pulse _ _ _ _ S eq_refl ltac:(discriminate)))).
  Qed.

  Lemma resolved rom mut snap s base vs n u b j v :
    P.pending rom mut snap s base vs n u b Branch ->
    0 < s BP -> j<depth s -> u Aux=j ->
    Snapshot.get snap 3 (slot s j)=Some v -> v<2^64 ->
    exists t,path rom mut snap s (n+14) snap t /\ ordinary t /\ t State=number Label /\
      t Data=v /\ t CP=slot s j /\ O.context s t /\
      t SP=base+N.of_nat (length vs) /\ Operands.stack snap (t SP) vs.
  Proof.
    intros [T H S _ F _ W V] L X E A U.
    assert (K:u Aux<depth u) by (now rewrite E,(depth_eq _ _ F)).
    pose proof (dispatch _ H S ltac:(unfold depth in K;lia)) as J.
    rewrite (proj2 (N.eqb_neq (u Aux) (depth u)) ltac:(lia)),
      (proj2 (N.ltb_ge (depth u) (u Aux)) ltac:(lia)) in J.
    assert (D:compute L.target_slot u pins=slot s j) by
      (rewrite (index _ (proj1 H) K);unfold slot;now rewrite E,(proj1 F)).
    assert (N:launched (step u) (M.header Control) (slot s j) Label) by
      (unfold launched;M.fields J;exact D).
    destruct (M.read rom mut snap _ _ Control _ v _ H S ltac:(M.free_state) eq_refl
      (conj A U) N) as [G [Q [S0 Y0]]].
    exists (StackPort.loaded u v). split;[exact (join _ _ _ _ _ _ _ _ _ _ T G)|].
    split;[exact Q|]. split;[exact S0|]. split;[exact Y0|].
    split;[change (step u CP=slot s j);rewrite J by (try discriminate;reflexivity);exact D|].
    split.
    - apply (O.trans _ _ _ (O.core _ _ F)).
      change (O.context u (step u)). unfold O.context. M.fields J.
    - change (step u SP=base+N.of_nat (length vs) /\ Operands.stack snap (step u SP) vs).
      rewrite J by (try discriminate;reflexivity). exact (conj W V).
  Qed.
  Definition record (loop accept:bool) :=
    both (put PC B.word) (both (put SP (cut 32 16 Logic.x))
      (both (if loop then put CP (Logic.inc B.cp) else skip)
        (if accept then B.read Values (Logic.pad 16 B.tos) 7 Push else Logic.goto Fetch))).
  Lemma restore t pc h loop accept :
    ordinary t -> t State=number Label -> t Data=R.label pc h loop accept ->
    pc<2^32 -> h<65536 -> t CP<32767 ->
    let z:=step t in
    z PC=pc /\ z SP=h /\ z CP=t CP+flag loop /\ O.context t z /\
    (if accept then (0 < t SP -> launched z (M.header Values) (t SP-1) Push)
     else z State=number Fetch).
  Proof.
    intros H S E A V K z.
    destruct (R.labels _ _ loop accept A V) as [_ [P0 [X [F Y0]]]].
    assert (J:M.row t (execute (record loop accept) t pins)).
    { intros r B0 D. rewrite (M.phase _ _ H S ltac:(M.free_state) r B0 D).
      change (Cycle.controller (number Label)) with L.label.
      unfold record,execute,L.label,Logic.when_. cbn [Logic.seqp fold_right].
      rewrite !Cycle.both_run,!Cycle.if_run.
      change (compute (Logic.atbit 48 Logic.x) t pins) with (field 48 1 (t Data)).
      change (compute (Logic.atbit 49 Logic.x) t pins) with (field 49 1 (t Data)).
      rewrite E,F,Y0,!truth_flag. destruct loop,accept;reflexivity. }
    unfold z. split.
    - rewrite J by (try discriminate;reflexivity). rewrite <-E in P0. destruct loop,accept;exact P0.
    - split.
      + rewrite J by (try discriminate;reflexivity). rewrite <-E in X. destruct loop,accept;exact X.
      + split.
        * rewrite J by (try discriminate;reflexivity). destruct loop,accept;
            try exact (eq_sym (N.add_0_r _));change ((t CP+1) mod 32768=t CP+1);apply N.mod_small;lia.
        * split.
          -- unfold O.context. destruct loop,accept;M.fields J.
          -- destruct accept;[intro Q;unfold launched|];destruct loop;M.fields J;
               exact (Pop.tos _ (proj1 H) ltac:(lia)).
  Qed.
End BranchJump.
