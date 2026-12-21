(* SPDX-License-Identifier: Apache-2.0 *)
(* The opcode-only signals are evaluated once, independently of data.
   The sign tests, operand size and architectural writeback mask are
   shared by the integer and floating-point instruction proofs. *)
From WAFER Require Export NumericPath.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath.
Module NumWords.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module I:=Logic.IntUnit.
  Definition lookup x : file := fun r=>match r with Op=>x | _=>0 end.
  Definition floating x := truth (compute Logic.floating (lookup x) pins).
  Definition wide x := truth (compute I.wide (lookup x) pins).
  Definition comparing x := truth (compute I.comparing (lookup x) pins).
  Definition fn x := compute I.fn (lookup x) pins.
  Definition select (w:bool) x := if w then x else x mod 2^32.
  Definition sign (w:bool) x := if w then field 63 1 x else field 31 1 x.
  Definition result op x := select (floating op || wide op) x.
  Lemma bound n (a:signal n) s :
    backed s -> compute a s pins < modulus n.
  Proof.
    intros [b <-]. rewrite convert. unfold pins. rewrite <-Mirror.correct. apply Bits.to_N_bounded.
  Qed.
  Lemma bool_signal (a:signal 1) s :
    backed s -> compute a s pins=flag (truth (compute a s pins)).
  Proof. intro B. apply BusStep.one. exact (bound _ _ _ B). Qed.
  Lemma fp s : backed s -> compute Logic.floating s pins=flag (floating (s Op)).
  Proof. intro B. exact (bool_signal Logic.floating s B). Qed.
  Lemma width s : backed s -> compute I.wide s pins=flag (wide (s Op)).
  Proof. intro B. exact (bool_signal I.wide s B). Qed.
  Lemma cmp s : compute I.comparing s pins=flag (comparing (s Op)).
  Proof.
    change (flag (negb (102 <? s Op))=flag (truth (flag (negb (102 <? s Op))))).
    now rewrite truth_flag.
  Qed.
  Lemma function s : compute I.fn s pins=fn (s Op).
  Proof. reflexivity. Qed.
  Lemma low n v : field 0 n v=clip n v.
  Proof. unfold field. change (modulus 0) with 1. now rewrite N.div_1_r. Qed.
  Lemma masked b (a:signal 64) s :
    compute (Logic.choose64 b a) s pins=select (truth (compute b s pins)) (compute a s pins).
  Proof.
    change ((if truth (compute b s pins) then compute a s pins else field 0 32 (compute a s pins))=
             select (truth (compute b s pins)) (compute a s pins)).
    now rewrite low.
  Qed.
  Lemma signbit b (a:signal 64) s :
    compute (Logic.signbit b a) s pins=sign (truth (compute b s pins)) (compute a s pins).
  Proof. reflexivity. Qed.
  Lemma lhs s : compute I.lhs s pins=select (wide (s Op)) (s Data).
  Proof. unfold I.lhs. now rewrite masked. Qed.
  Lemma rhs s : compute I.rhs s pins=select (wide (s Op)) (s Y).
  Proof. unfold I.rhs. now rewrite masked. Qed.
  Lemma output s : backed s -> compute U.result s pins=result (s Op) (s C).
  Proof.
    intro B. unfold U.result. rewrite masked,Choice.either8,(fp s B),(width s B),Addresses.or_flag,truth_flag.
    reflexivity.
  Qed.
  Lemma finish s v f :
    running s Finish -> result (s Op) (s C)=v -> s Fault=f ->
    calculated s 1 v f.
  Proof.
    intros A V F. destruct (NumericPath.finish s A) as [D [H K]].
    exists 1%nat,(step s). split;[lia|]. split;[exact (tick (fire _ _ A))|].
    split;[exact D|]. split;[|now rewrite K].
    rewrite (output _ (proj1 D)),H,(frozen _ Op (fire _ _ A) eq_refl). exact V.
  Qed.
End NumWords.
