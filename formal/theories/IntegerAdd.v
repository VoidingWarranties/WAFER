(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export WordConversion AddClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Words WasmWord NumericInstruction.
Module IntegerAdd.
  Local Open Scope N_scope.
  Definition op (w sub:bool) := if w then if sub then 125 else 124 else if sub then 107 else 106.
  Definition instruction (sub:bool) := Binop_i (if sub then BOI_sub else BOI_add).
  Definition eval (sub:bool) (a b:N) : Z :=
    if sub then (Z.of_N a-Z.of_N b)%Z else (Z.of_N a+Z.of_N b)%Z.
  Lemma truncate64 w x :
    NumWords.select w (x mod 2^64)=x mod modulus w.
  Proof.
    destruct w;[reflexivity|].
    change ((x mod (2^32*2^32)) mod 2^32=x mod 2^32).
    rewrite (N.Div0.mod_mul_r x (2^32) (2^32)),(N.mul_comm (2^32)),N.Div0.mod_add,N.Div0.mod_mod.
    reflexivity.
  Qed.
  Lemma sum w a b sub : b<2^64 ->
    NumWords.select w (Carry.word a b sub)=bits w (eval sub a b).
  Proof.
    intro L. unfold Carry.word. rewrite truncate64. apply N2Z.inj.
    rewrite N2Z.inj_mod. unfold bits. rewrite LebDigits.repr_spec by apply pos.
    unfold eval,Carry.wide. destruct sub.
    - assert (E:2^64=(if w then 1 else 2^32)*modulus w) by (destruct w;reflexivity).
      rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,
        E,N2Z.inj_mul;
        rewrite (Z.add_comm _ (Z.of_N a)),Z.add_sub_swap,Z_mod_plus_full;reflexivity.
    - now rewrite N2Z.inj_add.
  Qed.
  Lemma operation w sub a b :
    app_binop (instruction sub) (val w a) (val w b)=
      Some (pack w (eval sub (raw w a) (raw w b))).
  Proof. unfold eval. destruct w;[rewrite !raw64|rewrite !raw32];destruct sub;reflexivity. Qed.

  Theorem arithmetic w sub a b :
    refines (op w sub) (two (val w a) (val w b))
      (BI_binop (ty w) (instruction sub)) 3
      (ok (pack w (eval sub (raw w a) (raw w b)))).
  Proof.
    apply lift;[destruct w,sub;reflexivity|destruct w,sub;reflexivity|
      apply rs_binop_success;apply operation|].
    assert (F:NumWords.floating (op w sub)=false) by (destruct w,sub;reflexivity).
    assert (K:IntegerIssue.decode (op w sub)=IntegerIssue.Sum) by (destruct w,sub;reflexivity).
    assert (C:NumWords.comparing (op w sub)=false) by (destruct w,sub;reflexivity).
    assert (W:NumWords.wide (op w sub)=w) by (destruct w,sub;reflexivity).
    assert (S:(NumWords.fn (op w sub) =? 4)=sub) by (destruct w,sub;reflexivity).
    pose proof (AddClock.unmasked _ (raw w a) (raw w b) F K C) as G. cbv zeta in G.
    unfold NumWords.result in G. rewrite F,W,S in G. cbn [orb] in G.
    rewrite (select _ _ (bound w a)),(select _ _ (bound w b)),
      (sum _ _ _ _ (Operands.raw (val w b))),<-raw_pack in G. exact G.
  Qed.
End IntegerAdd.
