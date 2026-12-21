(* SPDX-License-Identifier: Apache-2.0 *)
(* Priority and class decoder. A complete byte table separates the
   instruction prefix, one-byte delimiters and all forbidden opcodes. *)
From WAFER Require Export LebRun.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine.
Module Choice.
  Local Open Scope N_scope.
  Module D:=Logic.DecodeUnit.
  Module B:=Logic.Bus.
  Definition inside x a b := negb (x <? a) && negb (b <? x).
  Definition member x values := existsb (fun v=>x =? clip 8 v) values.
  Lemma zone n (v:signal n) a b s p :
    compute (Logic.between v a b) s p=flag (inside (compute v s p) (clip n a) (clip n b)).
  Proof.
    unfold inside. rewrite <-Addresses.and_flag. reflexivity.
  Qed.
  Lemma either8 x y s p :
    compute (@bor 1 x y) s p=N.lor (compute x s p) (compute y s p).
  Proof. reflexivity. Qed.
  Inductive action :=
    | Unreachable | Nop | Else | EndBlock | Ret | Drop | Choose
    | Block | Immediate | ReservedZero | Float | Arithmetic | Invalid.
  Definition classify x :=
    if x =? 0 then Unreachable else if x =? 1 then Nop else
    if x =? 5 then Else else if x =? 11 then EndBlock else
    if x =? 15 then Ret else if x =? 26 then Drop else if x =? 27 then Choose else
    if inside x 2 4 then Block else
    if member x D.immediates || inside x 40 62 then Immediate else
    if member x [63;64] then ReservedZero else
    if member x [67;68] then Float else
    if inside x 69 191 then Arithmetic else Invalid.
  Definition handler k :=
    match k with
    | Unreachable => B.trap 1
    | Nop => Logic.goto Fetch
    | Else => both (put CP (Logic.dec B.cp))
        (B.read Control (Logic.pad 17 (Logic.dec B.cp)) 7 ElseLabel)
    | EndBlock => either (eqs B.cp B.bp) (Logic.goto Return)
        (both (put CP (Logic.dec B.cp)) (Logic.goto Fetch))
    | Ret => Logic.goto Return
    | Drop => both (put SP B.tos) (Logic.goto Fetch)
    | Choose => B.pop SelectCond
    | Block => B.read_byte BlockType
    | Immediate => D.leb_start Dispatch
    | ReservedZero => B.read_byte Reserved
    | Float => D.read_float
    | Arithmetic => B.pop OperandR
    | Invalid => B.trap 8
    end.
  Definition patch_for k := both (put Op B.byte) (handler k).
  Lemma class s r :
    execute D.decode s pins r =
    execute (patch_for (classify (compute B.byte s pins))) s pins r.
  Proof.
    unfold execute,D.decode,patch_for. rewrite !Cycle.both_run.
    cbn [Logic.switch fold_right fst snd].
    rewrite !Cycle.if_run,!Addresses.is_flag,either8,!zone,!Addresses.any,Addresses.or_flag,!truth_flag.
    set (x:=compute B.byte s pins). unfold classify,member.
    change (clip 8 0) with 0. change (clip 8 1) with 1. change (clip 8 5) with 5.
    change (clip 8 11) with 11. change (clip 8 15) with 15.
    change (clip 8 26) with 26. change (clip 8 27) with 27.
    change (clip 8 2) with 2. change (clip 8 4) with 4. change (clip 8 40) with 40.
    change (clip 8 62) with 62. change (clip 8 69) with 69. change (clip 8 191) with 191.
    repeat match goal with
    | |- context [handler (if ?b then _ else _)] => destruct b
    end;reflexivity.
  Qed.

  Definition admitted_byte x :=
    inside x 0 5 || inside x 11 17 || inside x 26 27 ||
    inside x 32 36 || inside x 40 191.
  Definition recognized k := match k with Invalid=>false|_=>true end.
  Definition all := map N.of_nat (seq 0 256).
  Lemma covered x : x<256 -> In x all.
  Proof.
    intro L. apply in_map_iff. exists (N.to_nat x). split;[apply N2Nat.id|].
    apply in_seq. lia.
  Qed.
  Lemma listed : length (filter admitted_byte all)=172%nat.
  Proof. vm_compute. reflexivity. Qed.
  Theorem precise x : x<256 -> recognized (classify x) = admitted_byte x.
  Proof.
    intro L.
    assert (E:forallb (fun x=>Bool.eqb (recognized (classify x)) (admitted_byte x)) all=true)
      by (vm_compute;reflexivity).
    apply Bool.eqb_true_iff. rewrite forallb_forall in E. now apply E,covered.
  Qed.
  Lemma low s : s Data<256 -> compute B.byte s pins=s Data.
  Proof. intro L. change ((s Data/1) mod 256=s Data). rewrite N.div_1_r. now apply N.mod_small. Qed.
  Lemma decoded s k r :
    ordinary s -> s State=number Decode -> s Data<256 -> classify (s Data)=k ->
    observation r=false -> r<>Done ->
    step s r = execute (patch_for k) s pins r.
  Proof.
    intros O S L K E F. rewrite (Machine.op s Decode r (proj2 O) S ltac:(discriminate)
      eq_refl E F). change (execute (Cycle.controller (number Decode)) s pins r) with
      (execute D.decode s pins r). now rewrite class,(low _ L),K.
  Qed.
  Lemma opcode s : ordinary s -> s State=number Decode -> s Data<256 ->
    step s Op=s Data.
  Proof.
    intros O S L.
    rewrite (decoded _ _ Op O S L eq_refl eq_refl ltac:(discriminate)).
    remember (classify (s Data)) as k. clear Heqk. rewrite <-(low s L).
    destruct O as [[b <-] N]. rewrite convert. unfold pins.
    rewrite <-Mirror.action,<-Mirror.correct.
    destruct k;reflexivity.
  Qed.

  Lemma unchanged s k r :
    ordinary s -> s State=number Decode -> s Data<256 -> classify (s Data)=k ->
    observation r=false -> r<>Done -> original (patch_for k) r=None ->
    step s r=s r.
  Proof.
    intros O S L K E F H. rewrite (decoded _ _ r O S L K E F).
    exact (untouched _ _ _ _ (proj1 O) H).
  Qed.
  Theorem forbidden s :
    ordinary s -> s State=number Decode -> s Data<256 ->
    admitted_byte (s Data)=false ->
    step s State=number Halt /\ step s Status=8.
  Proof.
    intros O S L U. rewrite <-(precise _ L) in U.
    destruct (classify (s Data)) eqn:K;try discriminate.
    split;rewrite (decoded _ _ _ O S L K);try discriminate;reflexivity.
  Qed.
End Choice.
