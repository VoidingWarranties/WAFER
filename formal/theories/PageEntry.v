(* SPDX-License-Identifier: Apache-2.0 *)
(* The zero following memory.size or memory.grow is a literal byte.
   A multi-byte LEB zero is not an alternative encoding here. *)
From Sable Require Export MemoryEntry.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire.
Module PageEntry.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition encoded a x d :=
    exists c, Reader.byte a=Some (x,c) /\ Reader.byte c=Some (0,d).
  Lemma launch rom s x a :
    Prefix.sees rom s x a -> Choice.classify x=Choice.ReservedZero ->
    CodePort.asks s Reserved /\ CodePort.context s (step s).
  Proof.
    intros V K. split.
    - unfold CodePort.asks,launched. repeat split;
        rewrite (Prefix.clock _ _ _ _ _ _ V K);try discriminate;reflexivity.
    - intros r R. apply (Prefix.preserve _ _ _ _ _ _ V K);destruct r;try discriminate;reflexivity.
  Qed.
  Theorem start rom mut snap s x a b :
    Prefix.ready rom s a -> encoded a x b -> Choice.classify x=Choice.ReservedZero ->
    exists t, path rom mut snap s 28 snap t /\
      ordinary t /\ t State=number Reserved /\ t Op=x /\ t Data=0 /\
      CodePort.context s t /\ CodePort.located rom t b.
  Proof.
    intros P [c [R Z]] K.
    destruct (Prefix.seen rom mut snap s a x c P R) as [u [A [V F]]].
    destruct (launch _ _ _ _ V K) as [G C].
    destruct (CodePort.at_byte rom mut snap u Decode Reserved c 0 b
      (Prefix.normal _ _ _ _ V) (Prefix.decode _ _ _ _ V) ltac:(discriminate)
      eq_refl ltac:(discriminate) (Prefix.next _ _ _ _ V) Z G) as [T [O [H [D L]]]].
    exists (CodePort.loaded u 0). split;[exact (omit _ _ _ _ _ _ _ _ (Path.compose A T))|].
    split;[exact O|]. split;[exact H|]. split;[exact (proj2 (Prefix.observed _ _ _ _ V))|].
    split;[exact D|]. split;[exact (CodePort.trans _ _ _ F (CodePort.context_byte _ _ C))|exact L].
  Qed.
  Lemma amount s : s State=number Reserved -> s Op=64 -> s Data=0 ->
    Pop.prior s (Logic.encoded Grow) s.
  Proof.
    intros S X Z r. rewrite Cycle.engine_case,S.
    change (execute Logic.DecodeUnit.reserved s pins r =
            run (Logic.Bus.pop Grow) s pins r (s r)).
    unfold execute,Logic.DecodeUnit.reserved. rewrite !Cycle.if_run.
    change (truth (compute (Logic.nonzero Logic.Bus.byte) s pins)) with
        (truth (flag (negb (field 0 8 (s Data) =? 0)))).
    change (truth (compute (Logic.opcode 17) s pins)) with (truth (flag (s Op=?17))).
    change (truth (compute (Logic.opcode 63) s pins)) with (truth (flag (s Op=?63))).
    now rewrite Z,X.
  Qed.

  Theorem growing rom mut snap s a b base k vs :
    at_pc rom snap s a base (VAL_int32 k::vs) -> encoded a 64 b ->
    exists t, path rom mut snap s 42 snap t /\
      ordinary t /\ t State=number Grow /\ Addresses.base t=MemoryPort.target k /\
      t SP=base+N.of_nat (length vs) /\ t SP<65535 /\
      Operands.stack snap (t SP) vs /\ Pop.context s t /\ CodePort.located rom t b.
  Proof.
    intros [P H A] E.
    destruct (start rom mut snap s 64 a b P E eq_refl) as [u [T [O [S [X [D [F C]]]]]]].
    assert (U:u SP=s SP) by (apply F;reflexivity). rewrite <-U in A,H.
    destruct (Operands.popped _ _ _ _ A) as [L [R K]].
    destruct (Pop.direct rom u mut snap Reserved Grow _ O S ltac:(discriminate)
      eq_refl ltac:(discriminate) (amount u S X D) L R)
      as [G [N [Q [I [V [B [_ [J _]]]]]]]].
    set (t:=StackPort.loaded u (Linear.raw (VAL_int32 k))) in *.
    exists t. split;[exact (join _ _ _ _ _ _ _ _ _ _ T (omit _ _ _ _ _ _ _ _ G))|].
    split;[exact N|]. split;[exact Q|].
    split;[unfold Addresses.base;rewrite V;apply Operands.narrow|].
    rewrite I. unfold Pop.top.
    pose proof (bound _ (proj1 O) SP) as W. change (u SP<65536) in W.
    cbn [length] in H. rewrite Nat2N.inj_succ in H.
    split;[lia|]. split;[lia|]. split;[exact K|].
    split;[exact (Pop.trans _ _ _ (Pop.basic _ _ F) B)|].
    split;[exact (proj1 C)|now rewrite J,(proj2 C)].
  Qed.
End PageEntry.
