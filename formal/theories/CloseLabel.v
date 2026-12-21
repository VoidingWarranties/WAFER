(* SPDX-License-Identifier: Apache-2.0 *)
(* A delimiter closes a nested label or starts a function return.
   The then-arm reaches 'else' and uses the saved continuation PC. *)
From WAFER Require Export OpenLabel.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module CloseLabel.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module M:=ObjectPort.
  Module P:=StackPut.
  Module O:=OpenLabel.
  Module B:=Logic.Bus.
  Definition closing := both (put CP (Logic.dec B.cp)) (Logic.goto Fetch).
  Definition decoded a := both (put Op B.byte) a.
  Lemma leave s :
    backed s -> 0 < s CP -> compute (Logic.dec B.cp) s pins=s CP-1.
  Proof.
    intros H L. exact (Records.dec 15 _ 1 (bound _ H CP) ltac:(lia)).
  Qed.
  Lemma end_row rom u b :
    Prefix.sees rom u 11 b ->
    M.row u (execute (decoded (if u CP =? u BP then Logic.goto Return else closing)) u pins).
  Proof.
    intros V r R D. rewrite (Prefix.clock _ _ _ _ Choice.EndBlock r V eq_refl R D).
    unfold execute,Choice.patch_for,decoded. cbn [Choice.handler].
    rewrite !Cycle.both_run,Cycle.if_run.
    change (truth (compute (eqs B.cp B.bp) u pins)) with (truth (flag (u CP =? u BP))).
    rewrite truth_flag. now destruct (u CP =? u BP).
  Qed.
  Definition resumed rom mut snap s base vs n b :=
    exists t,path rom mut snap s n snap t /\ at_pc rom snap t b base vs /\
       t CP=s CP-1 /\ O.context s t.
  Lemma resume rom mut snap s base vs n b t :
    path rom mut snap s n snap t -> ordinary t -> t State=number Fetch ->
    1 < s CP -> t CP=s CP-1 -> O.context s t ->
    t SP=base+N.of_nat (length vs) -> Operands.stack snap (t SP) vs ->
    CodePort.located rom t b -> resumed rom mut snap s base vs n b.
  Proof.
    intros T H S R G C0 L F K. exists t. split;[exact T|].
    split;[|now split]. constructor;[constructor;[exact H|exact S|lia|exact K]|exact L|exact F].
  Qed.
  Theorem end_block rom mut snap s a base vs b :
    at_pc rom snap s a base vs -> Reader.byte a=Some (11,b) ->
    0 < s BP -> s BP < s CP ->
    resumed rom mut snap s base vs 15 b.
  Proof.
    intros A0 E H0 D0. destruct (P.decoded rom mut snap _ _ _ _ _ _ A0 E)
      as [u [[T Q S R G K H V] U]].
    destruct G as [C0 G]. pose proof (end_row _ _ _ U) as J.
    assert (Y0:u CP =? u BP=false) by
      (destruct G as [_ [L _]];apply N.eqb_neq;lia).
    rewrite Y0 in J.
    destruct (M.single rom mut snap _ _ Q S ltac:(M.free_state)) as [F W].
    assert (D:step u SP=u SP) by (M.fields J).
    apply (resume _ _ _ _ _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _ T F) W).
    - M.fields J.
    - lia.
    - rewrite <-C0. rewrite J by (try discriminate;reflexivity).
      exact (leave _ (proj1 Q) ltac:(lia)).
    - apply (O.trans s u _ G). unfold O.context. M.fields J.
    - now rewrite D.
    - now rewrite D.
    - split;[exact (proj1 K)|]. rewrite J by (try discriminate;reflexivity). exact (proj2 K).
  Qed.

  Theorem returning rom mut snap s a base vs x b :
    at_pc rom snap s a base vs -> Reader.byte a=Some (x,b) ->
    (x=15 \/ (x=11 /\ s CP=s BP)) ->
    exists t,P.pending rom mut snap s base vs 15 t b Return.
  Proof.
    intros A0 E L0. destruct (P.decoded rom mut snap _ _ _ _ _ _ A0 E)
      as [u [[T Q S R G K H V] U]].
    assert (J:M.row u (execute (decoded (Logic.goto Return)) u pins)).
    { destruct L0 as [->|[-> B0]].
      - intros r D0 X. exact (Prefix.clock _ _ _ _ Choice.Ret _ U eq_refl D0 X).
      - pose proof (end_row _ _ _ U) as J.
        destruct G as [C0 [_ [B1 _]]]. now rewrite C0,B1,B0,N.eqb_refl in J. }
    destruct (M.single rom mut snap _ _ Q S ltac:(M.free_state)) as [F W].
    assert (D:step u SP=u SP) by (M.fields J).
    exists (step u). constructor.
    - exact (join _ _ _ _ _ _ _ _ _ _ T F).
    - exact W.
    - M.fields J.
    - exact R.
    - apply (Pop.trans _ _ _ G). unfold Pop.context. M.fields J.
    - split;[exact (proj1 K)|]. rewrite J by (try discriminate;reflexivity). exact (proj2 K).
    - now rewrite D.
    - now rewrite D.
  Qed.
  Theorem else_arm rom mut snap s a base vs b dest v :
    at_pc rom snap s a base vs -> Reader.byte a=Some (5,b) -> 1 < s CP ->
    Snapshot.get snap 3 (s CP-1)=Some v -> v<2^64 ->
    field 0 32 v=Reader.pc dest -> CodePort.valid rom dest ->
    resumed rom mut snap s base vs 29 dest.
  Proof.
    intros A0 E L0 B0 Z X I. destruct (P.decoded rom mut snap _ _ _ _ _ _ A0 E)
      as [u [[T Q S R G K H V] U]].
    assert (J:M.row u (execute (Choice.patch_for Choice.Else) u pins))
      by (intros r D0 X0;exact (Prefix.clock _ _ _ _ _ _ U eq_refl D0 X0)).
    pose proof (proj1 G) as C0.
    assert (L:compute (Logic.dec B.cp) u pins=s CP-1).
    { rewrite <-C0. apply leave;[exact (proj1 Q)|lia]. }
    assert (N:launched (step u) (M.header Control) (s CP-1) ElseLabel)
      by (unfold launched;M.fields J;exact L).
    destruct (M.read rom mut snap _ _ Control (s CP-1) v _ Q S ltac:(M.free_state)
      eq_refl (conj B0 Z) N) as [A [O0 [S0 D]]].
    set (t:=StackPort.loaded u v).
    pose proof (M.phase t ElseLabel O0 S0 ltac:(M.free_state)) as J0.
    destruct (M.single rom mut snap t _ O0 S0 ltac:(M.free_state)) as [F W].
    assert (C1:t CP=s CP-1).
    { change (step u CP=s CP-1). rewrite J by (try discriminate;reflexivity). exact L. }
    assert (Y0:O.context u t /\ t SP=u SP).
    { change (O.context u (step u) /\ step u SP=u SP). unfold O.context. M.fields J. }
    assert (M0:step t SP=u SP).
    { rewrite <-(proj2 Y0). M.fields J0. }
    apply (resume _ _ _ _ _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _
      (join _ _ _ _ _ _ _ _ _ _ T A) F) W).
    - M.fields J0.
    - exact L0.
    - rewrite <-C1. M.fields J0.
    - apply (O.trans s u _ (O.core _ _ G)). apply (O.trans u t _ (proj1 Y0)).
      unfold O.context. M.fields J0.
    - now rewrite M0.
    - now rewrite M0.
    - split;[exact I|]. rewrite J0 by (try discriminate;reflexivity).
      change (field 0 32 (t Data)=Reader.pc dest). unfold t. now rewrite D.
  Qed.
  Theorem reduces n es vs :
    reduce_simple [AI_label n es (v_to_e_list vs)] (v_to_e_list vs).
  Proof. apply rs_label_const. induction vs;[reflexivity|exact IHvs]. Qed.
End CloseLabel.
