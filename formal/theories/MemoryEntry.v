(* SPDX-License-Identifier: Apache-2.0 *)
(* Decode two LEB fields, pop all operands, and establish the precondition
   of the actual bounds checker. This includes nonminimal encodings. *)
From Sable Require Export MemoryOperands Retire MemoryRun.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Peripheral Machine Retire.
Module MemoryEntry.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition encoded a x al off d :=
    exists b c, Reader.byte a=Some (x,b) /\
      Reader.u32 b=Some (al,c) /\ Reader.u32 c=Some (off,d).
  Definition cost a d := (14*N.to_nat (Reader.pc d-Reader.pc a-1)+38)%nat.
  Lemma prefix rom mut snap s a x al off d :
    Prefix.ready rom s a -> encoded a x al off d -> Dispatch.access x ->
    exists t, path rom mut snap s (cost a d) snap t /\
      ordinary t /\ t State=number LoadAddr /\ t Op=x /\ t Aux=off /\
      CodePort.located rom t d /\ CodePort.context s t /\ off<2^32.
  Proof.
    intros P [b [c [R [A B]]]] X.
    destruct (Dispatch.memory_arguments rom mut snap s a x b c d al off P R X A B)
      as [es [fs [t [E [F [H [N [S [Q [U [L Z]]]]]]]]]]].
    pose proof (LebRun.span _ _ _ E) as J. pose proof (LebRun.span _ _ _ F) as K.
    pose proof (proj1 (proj2 (proj2
      (CodePort.advance _ _ _ _ (proj1 (Prefix.cursor _ _ _ P)) R)))) as W.
    exists t. split;[apply (duration _ _ _ _ _ _ _ _ (omit _ _ _ _ _ _ _ _ H));unfold cost;lia|].
    split;[exact N|]. split;[exact S|]. split;[exact Q|]. split;[exact U|].
    split;[exact L|]. split;[exact Z|exact (proj1 (proj2 (Prefix.u32 _ _ _ B)))].
  Qed.
  Record applicable rom snap s x off k d t : Prop := {
    typed : ordinary t;
    access : MemoryPort.active t pins snap k off x;
    here : CodePort.located rom t d;
    frame : Pop.context s t
  }.
  Lemma pre rom snap s x off k d t :
    ordinary t -> t State=number Access -> t Op=x ->
    t Data=Linear.raw (VAL_int32 k) -> t Aux=off ->
    s Pages=Snapshot.pages snap -> off<2^32 ->
    CodePort.located rom t d -> Pop.context s t -> applicable rom snap s x off k d t.
  Proof.
    intros O S X K A P L V G. constructor;[exact O| |exact V|exact G].
    constructor;[exact (proj2 O)|reflexivity|exact S|exact X| |exact A| |exact L].
    - unfold Addresses.base. rewrite K. apply Operands.narrow.
    - destruct G as [_ [_ [_ [E _]]]]. now rewrite E.
  Qed.

  Definition operands rom mut snap s a d x off k base vs bytes t :=
    path rom mut snap s (cost a d+bytes) snap t /\
    applicable rom snap s x off k d t /\
    t SP=base+N.of_nat (length vs) /\ Operands.stack snap (t SP) vs.
  Lemma loading rom mut snap s a d l al off k base vs :
    at_pc rom snap s a base (VAL_int32 k::vs) ->
    s Pages=Snapshot.pages snap -> encoded a (Payload.opcode l) al off d ->
    exists t, operands rom mut snap s a d (Payload.opcode l) off k base vs 14 t /\ t SP<65535.
  Proof.
    intros [P H T] M E. destruct (MemoryOperands.load_codes l) as [A B].
    destruct (prefix rom mut snap s a _ _ _ _ P E A) as [u [W [O [S [X [D [L [F V]]]]]]]].
    assert (U:u SP=s SP) by (apply F;reflexivity). rewrite <-U in T.
    destruct (MemoryOperands.first u rom mut snap _ _ O S T)
      as [Y0 [N [Q [I [K [G [R [C [J [T1 Z]]]]]]]]]].
    set (t:=StackPort.loaded u (Linear.raw (VAL_int32 k))) in *.
    unfold MemoryOperands.dest in Q. rewrite X,(proj2 (N.ltb_lt _ _) B) in Q.
    exists t. split;[|exact Z]. split;[exact (join _ _ _ _ _ _ _ _ _ _ W (omit _ _ _ _ _ _ _ _ Y0))|].
    split.
    - apply pre;[exact N|exact Q|now rewrite R|exact K|now rewrite J|exact M|exact V| |].
      + split;[exact (proj1 L)|now rewrite C,(proj2 L)].
      + exact (Pop.trans _ _ _ (Pop.basic _ _ F) G).
    - split;[|exact T1]. rewrite I. unfold Pop.top. cbn [length] in H. rewrite Nat2N.inj_succ in H. lia.
  Qed.
  Lemma storing rom mut snap s a d op al off k v base vs :
    at_pc rom snap s a base (v::VAL_int32 k::vs) ->
    s Pages=Snapshot.pages snap -> encoded a (MemoryPort.code op) al off d ->
    exists t, operands rom mut snap s a d (MemoryPort.code op) off k base vs 28 t /\
              t Y=Linear.raw v.
  Proof.
    intros [P H T] M E. destruct (MemoryOperands.store_codes op) as [A B].
    destruct (prefix rom mut snap s a _ _ _ _ P E A) as [u [W [O [S [X [D [L [F V]]]]]]]].
    assert (U:u SP=s SP) by (apply F;reflexivity). rewrite <-U in T.
    destruct (MemoryOperands.store u rom mut snap _ _ _ O S ltac:(now rewrite X) T)
      as [t [Y0 [N [Q [I [K [Z [G [R [C [J T1]]]]]]]]]]].
    exists t. split;[|exact Z]. split;[exact (join _ _ _ _ _ _ _ _ _ _ W (omit _ _ _ _ _ _ _ _ Y0))|].
    split.
    - apply pre;[exact N|exact Q|now rewrite R|exact K|now rewrite J|exact M|exact V| |].
      + split;[exact (proj1 L)|now rewrite C,(proj2 L)].
      + exact (Pop.trans _ _ _ (Pop.basic _ _ F) G).
    - split;[|exact T1]. rewrite I. unfold Pop.top. cbn [length] in H. rewrite !Nat2N.inj_succ in H. lia.
  Qed.
End MemoryEntry.
