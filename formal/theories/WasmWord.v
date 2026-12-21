(* SPDX-License-Identifier: Apache-2.0 *)
(* A uniform bridge between WasmCert's CompCert integers and N words. *)
From WAFER Require Export NumericInstruction IntegerIssue.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words.
Module WasmWord.
  Local Open Scope N_scope.
  Module W32:=Wasm_int.Int32.
  Module W64:=Wasm_int.Int64.
  Definition width (w:bool) : N := if w then 64 else 32.
  Definition modulus w := 2^width w.
  Definition half w := 2^(width w-1).
  Definition int (w:bool) := if w then W64.int else W32.int.
  Definition ty (w:bool) := if w then T_i64 else T_i32.
  Definition val (w:bool) : int w -> value :=
    match w as b return int b->value with true=>VAL_int64 | false=>VAL_int32 end.
  Definition raw w (x:int w) := Linear.raw (val w x).
  Definition pack (w:bool) z :=
    if w then VAL_int64 (W64.repr z) else VAL_int32 (W32.repr z).
  Definition bits w z := LebDigits.repr (modulus w) z.
  Definition signed w x : Z :=
    if x <? half w then Z.of_N x else (Z.of_N x-Z.of_N (modulus w))%Z.
  Lemma width_positive w : 0<width w.
  Proof. destruct w;reflexivity. Qed.
  Lemma pos w : 0<modulus w.
  Proof. destruct w;reflexivity. Qed.
  Lemma twice w : modulus w = 2 * half w.
  Proof. destruct w;reflexivity. Qed.
  Lemma bound w x : raw w x < modulus w.
  Proof.
    destruct w;[exact (Operands.raw (VAL_int64 x))|exact (Operands.raw32 x)].
  Qed.
  Lemma capped w : modulus w <= 2^64.
  Proof. destruct w;compute;discriminate. Qed.
  Lemma raw32 x : Z.of_N (raw false x)=W32.unsigned x.
  Proof. apply Z2N.id. apply W32.unsigned_range. Qed.
  Lemma raw64 x : Z.of_N (raw true x)=W64.unsigned x.
  Proof. apply Z2N.id. apply W64.unsigned_range. Qed.
  Lemma canonical w x : pack w (Z.of_N (raw w x))=val w x.
  Proof.
    destruct w;unfold pack;[now rewrite raw64,W64.repr_unsigned|now rewrite raw32,W32.repr_unsigned].
  Qed.
  Lemma raw_pack w z : Linear.raw (pack w z)=bits w z.
  Proof.
    destruct w;unfold pack,Linear.raw;cbn [Linear.unsigned];
      [rewrite W64.unsigned_repr_eq|rewrite W32.unsigned_repr_eq];reflexivity.
  Qed.
  Lemma small w n : n<modulus w -> bits w (Z.of_N n)=n.
  Proof. apply LebDigits.repr_nat. Qed.
  Lemma natural w n : bits w (Z.of_N n) = n mod modulus w.
  Proof. unfold bits,LebDigits.repr. now rewrite <-N2Z.inj_mod,N2Z.id. Qed.
  Lemma select w x : x<modulus w -> NumWords.select w x=x.
  Proof. destruct w;intro B;[reflexivity|apply N.mod_small;exact B]. Qed.
  Lemma truncate w x : x<2^64 -> NumWords.select w x=x mod modulus w.
  Proof. destruct w;intro B;[symmetry;apply N.mod_small;exact B|reflexivity]. Qed.

  Lemma signed32 x : signed false (raw false x)=W32.signed x.
  Proof.
    unfold signed,W32.signed. change W32.half_modulus with (Z.of_N (half false)).
    destruct (N.ltb_spec (raw false x) (half false)),(Coqlib.zlt _ _);
      rewrite <-raw32 in *;try lia;reflexivity.
  Qed.
  Lemma signed64 x : signed true (raw true x)=W64.signed x.
  Proof.
    unfold signed,W64.signed. change W64.half_modulus with (Z.of_N (half true)).
    destruct (N.ltb_spec (raw true x) (half true)),(Coqlib.zlt _ _);
      rewrite <-raw64 in *;try lia;reflexivity.
  Qed.
  Definition negative w x := half w <=? x.
  Lemma neg w x : negative w x=negb (x <? half w).
  Proof. unfold negative. now rewrite N.leb_antisym. Qed.
  Lemma sign w x : x<modulus w -> NumWords.sign w x=flag (negative w x).
  Proof.
    intro B. pose proof (BusStep.one (NumWords.sign w x)) as K.
    assert (U:NumWords.sign w x<2) by
      (destruct w;[exact (Addresses.bound 1 (x/Words.modulus 63))|
                   exact (Addresses.bound 1 (x/Words.modulus 31))]).
    rewrite (K U). f_equal.
    assert (E:truth (NumWords.sign w x)=(modulus w<=?2*x)).
    { destruct w;[exact (LoadWord.high 63 x B)|exact (LoadWord.high 31 x B)]. }
    rewrite E,twice. unfold negative. apply Bool.eq_true_iff_eq. rewrite !N.leb_le. lia.
  Qed.
  Lemma signed_spec w x :
    signed w x=if negative w x then (Z.of_N x-Z.of_N (modulus w))%Z else Z.of_N x.
  Proof. unfold signed. rewrite neg. now destruct (_ <? _). Qed.
  Lemma boolean b : Linear.raw (VAL_int32 (wasm_bool b))=flag b.
  Proof. now destruct b. Qed.
  Lemma log_limit n a : n>0 -> (a<2^n <-> N.log2 a<n).
  Proof.
    intro B. destruct (N.eq_dec a 0) as [->|H].
    - assert (0<2^n) by (apply N.neq_0_lt_0;apply N.pow_nonzero;lia).
      change (0 < 2^n <-> 0 < n). lia.
    - apply N.log2_lt_pow2;lia.
  Qed.
  Lemma log_bound w x : N.log2 (raw w x)<width w.
  Proof. apply log_limit;[pose proof (width_positive w);lia|apply bound]. Qed.
End WasmWord.
