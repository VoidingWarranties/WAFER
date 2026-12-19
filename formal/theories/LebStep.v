(* SPDX-License-Identifier: Apache-2.0 *)
(* Decode states for byte input, sign expansion and resumption. *)
From Sable Require Export LebDigits.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine LebDigits.
Module LebStep.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Module L := Logic.DecodeUnit.
  Record stable (s t:file) : Prop := {
    preserved : CodePort.context s t;
    opcode : t Op=s Op;
    target : t LebReturn=s LebReturn;
    aux : t Aux=s Aux
  }.
  Lemma trans s t u : stable s t -> stable t u -> stable s u.
  Proof.
    intros [A B C D] [E F G H]. constructor.
    - exact (CodePort.trans _ _ _ A E).
    - now rewrite F.
    - now rewrite G.
    - now rewrite H.
  Qed.
  Lemma asks s : Cycle.normal s -> s State=number Leb -> CodePort.asks s ByteIn.
  Proof.
    intros N S. apply (CodePort.byte_read s Leb ByteIn N S ltac:(discriminate) eq_refl).
    intro r. rewrite Cycle.engine_case,S. reflexivity.
  Qed.
  Ltac static O S := apply (keep _ _ _ O S);try discriminate;reflexivity.
  Ltac context_of ph O S :=
    apply (CodePort.context_step _ ph O S);try discriminate;
      [reflexivity|intros r R;destruct r;try discriminate;reflexivity].
  Lemma arrival s b : ordinary s -> s State=number Leb ->
    let z:=CodePort.loaded s b in
    stable s z /\ z Groups=s Groups /\ acc z=acc s.
  Proof.
    intros O S z. split.
    - constructor.
      + apply CodePort.context_byte. context_of Leb O S.
      + change (step s Op=s Op). static O S.
      + change (step s LebReturn=s LebReturn). static O S.
      + change (step s Aux=s Aux). static O S.
    - split.
      + change (step s Groups=s Groups). static O S.
      + change (acc (step s)=acc s). unfold acc.
        rewrite (keep _ _ HighGroup O S),(keep _ _ Y O S);try discriminate;reflexivity.
  Qed.
  Lemma digit_action s r : r<>State -> r<>Status ->
    execute (Cycle.controller (number ByteIn)) s pins r =
    execute (L.shift_group (Logic.bits_lo 7 Logic.x)) s pins r.
  Proof.
    intros A B. change (execute L.byte_in s pins r = execute (L.shift_group (Logic.bits_lo 7 Logic.x)) s pins r).
    unfold execute,L.byte_in. rewrite Cycle.both_run,!Cycle.if_run.
    repeat match goal with |- context [if ?b then _ else _]=>destruct b end;destruct r;try reflexivity;contradiction.
  Qed.
  Lemma shifted s b : ordinary s -> s State=number ByteIn -> s Data=b ->
    s Groups<10 ->
    let t:=step s in
    acc t=shift (acc s) (clip 7 b) /\ sign t=neg (clip 7 b) /\ t Groups=s Groups+1.
  Proof.
    intros O S D G t.
    assert (F:field 0 7 (s Data)=clip 7 b).
    { unfold field. change (modulus 0) with 1. now rewrite N.div_1_r,D. }
    assert (U:clip 7 b<128) by exact (Addresses.bound 7 b).
    assert (H: t HighGroup=high (clip 7 b) /\ t Y=low s (clip 7 b)).
    { unfold t. rewrite <-F. split;rewrite (Machine.op _ _ _ (proj2 O) S);
        try discriminate;try reflexivity;rewrite digit_action;try discriminate;reflexivity. }
    destruct (joined s t _ (proj1 O) U (proj1 H) (proj2 H)) as [J K].
    split;[exact J|]. split;[exact K|].
    unfold t. rewrite (Machine.op _ _ _ (proj2 O) S);try discriminate;try reflexivity.
    rewrite digit_action by discriminate. change ((s Groups+1) mod 16=s Groups+1). apply N.mod_small. lia.
  Qed.

  Lemma byte_state s b : Cycle.normal s -> s State=number ByteIn ->
    s Data=b -> b<256 ->
    step s State=
      if b <? 128 then number Extend else
      if s Groups+1 =? budget (s Op) then number Halt else number Leb.
  Proof.
    intros N S D B. rewrite (Machine.op _ _ State N S ltac:(discriminate) eq_refl eq_refl ltac:(discriminate)).
    change (execute (Cycle.controller (number ByteIn)) s pins State)
      with (execute L.byte_in s pins State).
    unfold execute,L.byte_in. rewrite Cycle.both_run,!Cycle.if_run.
    change (truth (compute (inv (Logic.atbit 7 Logic.x)) s pins))
      with (truth (1-field 7 1 (s Data))).
    change (truth (compute (eqs (rd Groups) (mux (Logic.opcode 66) (lit 4 9) (lit 4 4))) s pins))
      with (truth (flag (s Groups =? if truth (flag (s Op =? 66)) then 9 else 4))).
    assert (H:truth (1-field 7 1 b)=(b <? 128)).
    {
      change (truth (1-((b/128) mod 2))=(b <? 128)).
      rewrite N.mod_small by (apply N.Div0.div_lt_upper_bound;lia).
      destruct (N.ltb_spec b 128).
      - now rewrite N.div_small.
      - assert (Q:b/128=1) by (symmetry;apply N.div_unique with (b-128);lia).
        now rewrite Q. }
    rewrite D,H,!truth_flag.
    assert (J:(s Groups =? if s Op =? 66 then 9 else 4)=(s Groups+1 =? budget (s Op))).
    { unfold budget. apply Bool.eq_true_iff_eq. rewrite !N.eqb_eq. destruct (s Op =? 66);lia. }
    rewrite J. destruct (b <? 128),(s Groups+1 =? budget (s Op));reflexivity.
  Qed.
  Lemma byte_preserved s : ordinary s -> s State=number ByteIn ->
    stable s (step s) /\ step s PC=s PC.
  Proof.
    intros O S. split.
    - constructor;[context_of ByteIn O S|static O S|static O S|static O S].
    - static O S.
  Qed.
End LebStep.
