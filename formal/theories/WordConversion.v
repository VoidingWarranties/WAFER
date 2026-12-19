(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Bitwise.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Words WasmWord NumericInstruction.
Module WordConversion.
  Local Open Scope N_scope.
  Theorem wrap x :
    refines 167 (one (VAL_int64 x)) (BI_cvtop T_i32 CVO_convert T_i64 (Some SX_U))
      2 (ok (VAL_int32 (wasm_wrap x))).
  Proof.
    apply lift;[reflexivity|reflexivity|apply rs_convert_success;reflexivity|].
    apply Bitwise.direct;[reflexivity|reflexivity|].
    change (raw true x mod 2^32=Linear.raw (pack false (W64.unsigned x))).
    now rewrite raw_pack,<-raw64,natural.
  Qed.
  Theorem extend_unsigned x :
    refines 173 (one (VAL_int32 x)) (BI_cvtop T_i64 CVO_convert T_i32 (Some SX_U))
      2 (ok (VAL_int64 (wasm_extend_u x))).
  Proof.
    apply lift;[reflexivity|reflexivity|apply rs_convert_success;reflexivity|].
    apply Bitwise.direct;[reflexivity|reflexivity|].
    change (raw false x mod 2^32=Linear.raw (pack true (W32.unsigned x))).
    pose proof (bound false x) as L. change (raw false x<2^32) in L.
    rewrite raw_pack,<-raw32,(N.mod_small _ _ L),small;[reflexivity|].
    change (raw false x<2^64). lia.
  Qed.
  Lemma extend x : x<2^32 ->
    (if truth (field 31 1 x) then white 32 else 0)*2^32 + x mod 2^32 =
    bits true (signed false x).
  Proof.
    intro B. rewrite (N.mod_small _ _ B),signed_spec.
    change (field 31 1 x) with (NumWords.sign false x).
    rewrite (sign false x B),truth_flag.
    destruct (negative false x) eqn:S.
    - apply N2Z.inj. unfold bits. rewrite LebDigits.repr_spec by apply pos.
      change (modulus false) with (2^32). change (modulus true) with (2^64).
      change (white 32) with 4294967295. apply Z.mod_unique with (-1)%Z;[left;lia|lia].
    - rewrite small;[now rewrite N.mul_0_l,N.add_0_l|change (x<2^64);lia].
  Qed.
  Theorem extend_signed x :
    refines 172 (one (VAL_int32 x)) (BI_cvtop T_i64 CVO_convert T_i32 (Some SX_S))
      2 (ok (VAL_int64 (wasm_extend_s x))).
  Proof.
    apply lift;[reflexivity|reflexivity|apply rs_convert_success;reflexivity|].
    apply Bitwise.direct;[reflexivity|reflexivity|].
    change ((if truth (field 31 1 (raw false x)) then white 32 else 0)*2^32 +
      raw false x mod 2^32=Linear.raw (pack true (W32.signed x))).
    rewrite raw_pack,<-signed32. apply extend. exact (bound false x).
  Qed.

  Lemma round_trip v t :
    t_length (typeof v)=t_length t ->
    Linear.raw (wasm_deserialise (operations.bits v) t)=Linear.raw v.
  Proof.
    intro E. rewrite Linear.bits_ok. unfold Linear.encoded. rewrite Payload.read_bits;
      [|now rewrite Memdata.encode_int_length].
    unfold Payload.word. rewrite Memdata.decode_encode_int,Z.mod_small;[apply N2Z.id|].
    destruct v as [i|i|f|f].
    - pose proof (Operands.raw32 i). change (0<=Z.of_N (Linear.raw (VAL_int32 i))<4294967296)%Z. lia.
    - pose proof (Operands.raw (VAL_int64 i)).
      change (0<=Z.of_N (Linear.raw (VAL_int64 i))<18446744073709551616)%Z. lia.
    - pose proof (Int.unsigned_range (Float32.to_bits f)) as B.
      change (0<=Int.unsigned (Float32.to_bits f)<4294967296)%Z in B.
      change (0<=Z.of_N (Z.to_N (Int.unsigned (Float32.to_bits f)))<4294967296)%Z. lia.
    - pose proof (Operands.raw (VAL_float64 f)).
      change (0<=Z.of_N (Linear.raw (VAL_float64 f))<18446744073709551616)%Z. lia.
  Qed.
  Definition source (w to_float:bool) : Type :=
    if to_float then int w else if w then float else float32.
  Definition argument w to_float : source w to_float -> value :=
    match to_float as b return source w b->value with
    | true=>val w
    | false=>match w as wide return source wide false->value with
          true=>VAL_float64 | false=>VAL_float32 end
    end.
  Definition kind (w to_float:bool) :=
    if to_float then if w then T_f64 else T_f32 else ty w.
  Definition op (w to_float:bool) :=
    if to_float then if w then 191 else 190 else if w then 189 else 188.
  Theorem reinterpret w flag x :
    let v:=argument w flag x in let t:=kind w flag in
    refines (op w flag) (one v) (BI_cvtop t CVO_reinterpret (typeof v) None)
      2 (ok (wasm_deserialise (operations.bits v) t)).
  Proof.
    intros v t. apply lift;[destruct w,flag;reflexivity|destruct w,flag;reflexivity|
      apply rs_reinterpret;destruct v;reflexivity|].
    apply Bitwise.direct;[destruct w,flag;reflexivity|destruct w,flag;reflexivity|].
    rewrite round_trip by (unfold v,t;destruct w,flag;reflexivity).
    transitivity (NumWords.select w (Linear.raw v)).
    - unfold v. destruct w,flag;reflexivity.
    - apply select. unfold v. destruct w,flag;try apply Operands.raw;try apply Operands.raw32.
      pose proof (Int.unsigned_range (Float32.to_bits x)) as B.
      change (0<=Int.unsigned (Float32.to_bits x)<4294967296)%Z in B.
      change (Z.to_N (Int.unsigned (Float32.to_bits x))<2^32). lia.
  Qed.
End WordConversion.
