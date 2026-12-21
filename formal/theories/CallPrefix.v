(* SPDX-License-Identifier: Apache-2.0 *)
(* Preserve the original continuation PC across the reserved byte,
   table length and selector reads. *)
From WAFER Require Export BranchPrefix.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix.
Module CallPrefix.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module C:=Logic.Calls.
  Module R:=Records.
  Lemma read rom mut snap s base vs n u b ph k a v (p:phase) :
    P.pending rom mut snap s base vs n u b ph ->
    M.free ph -> M.sparse k=true -> M.entry snap k a v ->
    launched (step u) (M.header k) a p -> stable u (step u) ->
    let t:=StackPort.loaded u v in
    P.pending rom mut snap s base vs (n+14) t b p /\ t Data=v.
  Proof.
    intros Q F K E J [G Y0] t.
    destruct (M.read rom mut snap _ _ _ _ _ _
      (P.normal _ _ _ _ _ _ _ _ _ _ Q) (P.phase_is _ _ _ _ _ _ _ _ _ _ Q)
      F K E J) as [T [O [S V]]].
    assert (D:CodePort.context u t).
    { intros r H. rewrite <- (G _ H). destruct r;try discriminate;reflexivity. }
    split;[|exact V]. apply (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q T O S);[|exact D].
    apply (located rom u);[exact (P.position _ _ _ _ _ _ _ _ _ _ Q)|].
    split;[exact (Pop.basic _ _ D)|exact Y0].
  Qed.
  Theorem direct rom mut snap s a base vs j b c :
    at_pc rom snap s a base vs -> Reader.byte a=Some (16,b) ->
    Reader.u32 b=Some (j,c) ->
    exists es t,LebRun.stream b c es /\
      P.pending rom mut snap s base vs (Prefix.cost es+1) t c Call /\ t Aux=j.
  Proof.
    intros A E X. destruct (P.index rom mut snap _ _ _ _ _ _ _ _ A E eq_refl eq_refl X)
      as [es [u [F [Q [U [A0 B0]]]]]].
    pose proof (M.dispatch _ _ (P.normal _ _ _ _ _ _ _ _ _ _ Q)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) U) as G.
    exists es,(step u). split;[exact F|]. split.
    - apply (once _ _ _ _ _ _ _ _ _ _ _ Q ltac:(M.free_state)).
      + M.fields G.
      + stable_row G.
    - rewrite G by (try discriminate;reflexivity). exact A0.
  Qed.
  Lemma reserved rom mut snap s base vs n u b x c :
    P.pending rom mut snap s base vs n u b States.Dispatch -> u Op=17 ->
    Reader.byte b=Some (x,c) ->
    exists t,P.pending rom mut snap s base vs (n+14) t c Reserved /\
      t Data=x /\ t Op=17 /\ t Aux=u Aux.
  Proof.
    intros Q E X. pose proof (P.normal _ _ _ _ _ _ _ _ _ _ Q) as O.
    pose proof (P.phase_is _ _ _ _ _ _ _ _ _ _ Q) as S.
    pose proof (M.dispatch _ _ O S E) as G.
    assert (D:CodePort.asks u Reserved) by (unfold CodePort.asks,launched;M.fields G).
    destruct (CodePort.at_byte rom mut snap u _ _ b x c O S ltac:(discriminate)
      eq_refl ltac:(discriminate) (P.position _ _ _ _ _ _ _ _ _ _ Q) X D)
      as [T [H [J [V C0]]]].
    exists (CodePort.loaded u x). split.
    - apply (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q (omit _ _ _ _ _ _ _ _ T) H J C0).
      intros r Y0. assert (L:CodePort.loaded u x r=step u r) by (destruct r;try discriminate;reflexivity).
      rewrite L,G;destruct r;try discriminate;reflexivity.
    - split;[exact V|].
      change (step u Op=17 /\ step u Aux=u Aux). M.fields G. exact E.
  Qed.
  Lemma zero t :
    ordinary t -> t State=number Reserved -> t Op=17 -> t Data=0 ->
    M.row t (execute (B.read Boot (lit 32 0) 7 TableSize) t pins).
  Proof.
    intros O S E X r H D. rewrite (M.phase _ _ O S ltac:(M.free_state) r H D).
    change (Cycle.controller (number Reserved)) with Logic.DecodeUnit.reserved.
    unfold Logic.DecodeUnit.reserved,execute. rewrite !Cycle.if_run.
    change (compute (Logic.nonzero B.byte) t pins) with (flag (negb (field 0 8 (t Data) =? 0))).
    change (compute (Logic.opcode 17) t pins) with (flag (t Op =? 17)). now rewrite X,E.
  Qed.

  Definition mailbox snap len :=
    exists entry,entry<2^32 /\ len<2^32 /\ Snapshot.get snap 0 0=Some (R.pair entry len).
  Definition size_cost es := (Prefix.cost es+14+14+14)%nat.
  Theorem indirect rom mut snap s a base vs n j b c d len :
    at_pc rom snap s a base (VAL_int32 n::vs) ->
    Reader.byte a=Some (17,b) -> Reader.u32 b=Some (j,c) -> Reader.byte c=Some (0,d) ->
    mailbox snap len ->
    exists es t,LebRun.stream b c es /\
      P.pending rom mut snap s base vs (size_cost es) t d Indirect /\
      field 0 32 (t Data)=selector n /\ field 32 32 (t Y)=len /\ t Aux=j.
  Proof.
    intros A E X D [entry [L [U F]]].
    destruct (P.index rom mut snap _ _ _ _ _ _ _ _ A E eq_refl eq_refl X)
      as [es [u [T [Q [O0 [A0 B0]]]]]].
    destruct (reserved _ _ _ _ _ _ _ _ _ _ _ Q O0 D) as [t [P0 [Z [Y0 J]]]].
    pose proof (zero _ (P.normal _ _ _ _ _ _ _ _ _ _ P0)
      (P.phase_is _ _ _ _ _ _ _ _ _ _ P0) Y0 Z) as K.
    set (v:=R.pair entry len).
    destruct (read _ _ _ _ _ _ _ _ _ _ Boot 0 v TableSize P0 ltac:(M.free_state)
      eq_refl (conj F (R.cap _ _ L U)) ltac:(unfold launched;M.fields K)
      ltac:(stable_row K)) as [Q1 M0].
    set (p:=StackPort.loaded t v) in *.
    assert (J0:p Aux=j).
    { change (step t Aux=j). rewrite K by (try discriminate;reflexivity). now rewrite <-A0. }
    assert (G:Pop.prior p (Logic.encoded Indirect) (BasicControl.right p)).
    { intro r. rewrite Cycle.engine_case,(P.phase_is _ _ _ _ _ _ _ _ _ _ Q1). reflexivity. }
    destruct (BasicControl.consume _ _ _ _ _ _ _ _ _ _ _ _ _ Q1
      ltac:(discriminate) eq_refl ltac:(discriminate) G
      ltac:(apply Retire.unchanged;intros r R0;destruct r;try discriminate;reflexivity))
      as [z [Q2 [V W]]].
    exists es,z. split;[exact T|]. split;[exact Q2|].
    rewrite V,(W Y eq_refl),(W Aux eq_refl).
    split;[apply Records.small,Operands.raw32|].
    change (field 32 32 (p Data)=len /\ p Aux=j).
    rewrite M0. exact (conj (proj2 (R.split_pair _ _ L U)) J0).
  Qed.
End CallPrefix.
