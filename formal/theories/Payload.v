(* SPDX-License-Identifier: Apache-2.0 *)
(* Numeric interpretation of the read transaction and push state. *)
From Sable Require Export Linear Addresses.
From Coq Require Import List NArith ZArith Lia Bool.
Import ListNotations Words Mirror.
Module Payload.
  Local Open Scope N_scope.
  Definition word bs := Z.to_N (Memdata.decode_int bs).
  Definition span n := modulus (8*n).
  Lemma power n : ModelReview.radix n = Z.of_N (span n).
  Proof.
    unfold ModelReview.radix,span,modulus. rewrite two_p_equiv,N2Z.inj_pow.
    f_equal. rewrite nat_N_Z, Nat2Z.inj_mul. lia.
  Qed.
  Lemma bound bs : word bs < span (Datatypes.length bs).
  Proof.
    pose proof (Memdata.int_of_bytes_range bs) as B.
    change (0<=Memdata.decode_int bs<ModelReview.radix (Datatypes.length bs))%Z in B.
    rewrite power in B. unfold word. lia.
  Qed.
  Lemma natural bs : Memdata.decode_int bs = Z.of_N (word bs).
  Proof.
    unfold word. pose proof (Memdata.int_of_bytes_range bs) as B.
    change (0<=Memdata.decode_int bs<ModelReview.radix (Datatypes.length bs))%Z in B. lia.
  Qed.
  Lemma read_bits bs t :
    Datatypes.length bs = t_length t ->
    Linear.raw (wasm_deserialise bs t) = word bs.
  Proof.
    pose proof (Memdata.int_of_bytes_range bs) as B.
    change (0<=Memdata.decode_int bs<ModelReview.radix (Datatypes.length bs))%Z in B.
    intro H. rewrite H in B. destruct t; unfold Linear.raw,Linear.unsigned,wasm_deserialise,word.
    - rewrite Wasm_int.Int32.unsigned_repr; [reflexivity|].
      change (0<=Memdata.decode_int bs < 4294967296)%Z in B.
      change (0<=Memdata.decode_int bs <= 4294967295)%Z. lia.
    - rewrite Wasm_int.Int64.unsigned_repr; [reflexivity|].
      change (0<=Memdata.decode_int bs < 18446744073709551616)%Z in B.
      change (0<=Memdata.decode_int bs <= 18446744073709551615)%Z. lia.
    - rewrite Float32.to_of_bits,Int.unsigned_repr; [reflexivity|].
      change (0<=Memdata.decode_int bs < 4294967296)%Z in B.
      change (0<=Memdata.decode_int bs <= 4294967295)%Z. lia.
    - rewrite Float.to_of_bits,Int64.unsigned_repr; [reflexivity|].
      change (0<=Memdata.decode_int bs < 18446744073709551616)%Z in B.
      change (0<=Memdata.decode_int bs <= 18446744073709551615)%Z. lia.
  Qed.

  Definition widened n extra (x:N) :=
    (if span n <=? 2*x then span extra - 1 else 0)*span n+x.
  Lemma over bs :
    (ModelReview.radix (Datatypes.length bs) <=? 2*Memdata.decode_int bs)%Z =
    (span (Datatypes.length bs) <=? 2*word bs).
  Proof.
    rewrite power,natural. apply Bool.eq_true_iff_eq. rewrite Z.leb_le,N.leb_le. lia.
  Qed.
  Theorem widened_value bs sign extra :
    let n:=Datatypes.length bs in
    word (sign_extend sign (n+extra) bs) =
    match sign with SX_S => widened n extra (word bs) | SX_U => word bs end.
  Proof.
    intros n. unfold word at 1. unfold n. rewrite ModelReview.extended. cbv zeta.
    rewrite over,natural,!power. unfold widened.
    pose proof (Words.nz (8*extra)) as K. change (span extra<>0) in K.
    destruct sign; cbn [andb]; destruct (span (Datatypes.length bs) <=? 2*word bs) eqn:E;
      rewrite ?Z.add_0_r,?Z2N.id,?N2Z.id; try reflexivity; apply N2Z.inj;
      rewrite ?N2Z.inj_add,?N2Z.inj_mul,?N2Z.inj_sub by lia; try lia.
    all: match goal with |- context[if ?c then _ else _] => let v := match type of E with _ = ?b => b end in assert (Q:c=v) by exact E;rewrite Q end.
    all: rewrite Z2N.id by nia; change (Z.of_N 1) with 1%Z; change (Z.of_N 0) with 0%Z;try ring.
    now rewrite Z.add_comm.
  Qed.
  Lemma fill_length w n bs : Datatypes.length (bytes_takefill w n bs) = n.
  Proof. revert bs. induction n; intros [|b bs]; cbn [bytes_takefill Datatypes.length];auto. Qed.
  Lemma extended_length sign n bs : Datatypes.length (sign_extend sign n bs) = n.
  Proof. apply fill_length. Qed.

  (* The opcode descriptions below are independent of the implementation's
     membership tests. Width is the number of payload bytes. *)
  Inductive reading :=
  | L32 | L64 | F32 | F64
  | I32Byte (sign:sx) | I32Half (sign:sx)
  | I64Byte (sign:sx) | I64Half (sign:sx) | I64Word (sign:sx).
  Definition opcode l :=
    match l with
    | L32 => 40 | L64 => 41 | F32 => 42 | F64 => 43
    | I32Byte SX_S => 44 | I32Byte SX_U => 45
    | I32Half SX_S => 46 | I32Half SX_U => 47
    | I64Byte SX_S => 48 | I64Byte SX_U => 49
    | I64Half SX_S => 50 | I64Half SX_U => 51
    | I64Word SX_S => 52 | I64Word SX_U => 53
    end.
  Definition ty l :=
    match l with
    | L32 | I32Byte _ | I32Half _ => T_i32
    | F32 => T_f32 | F64 => T_f64 | _ => T_i64
    end.
  Definition packed l :=
    match l with
    | I32Byte sign | I64Byte sign => Some (Tp_i8,sign)
    | I32Half sign | I64Half sign => Some (Tp_i16,sign)
    | I64Word sign => Some (Tp_i32,sign)
    | _ => None
    end.
  Definition bytes l :=
    match packed l with Some (tp,_) => tp_length tp | _ => t_length (ty l) end.
  Definition extend l bs :=
    match packed l with Some (_,sx) => sign_extend sx (t_length (ty l)) bs | _ => bs end.
  Definition widen l v :=
    match packed l with
    | Some (_,SX_S) => widened (bytes l) (t_length (ty l)-bytes l) v
    | _ => v
    end.
  Ltac cases l := destruct l; try match goal with s:sx |- _ => destruct s end.
  Lemma read_spec l bs :
    Datatypes.length bs = bytes l ->
    Linear.raw (wasm_deserialise (extend l bs) (ty l)) = widen l (word bs).
  Proof.
    intro L. rewrite read_bits.
    - unfold extend,widen.
      destruct (packed l) as [[tp sg]|] eqn:E; [|reflexivity].
      assert (R:(bytes l<=t_length (ty l))%nat) by (cases l;vm_compute;lia).
      replace (t_length (ty l)) with (Datatypes.length bs + (t_length (ty l)-bytes l))%nat
        at 1 by lia. rewrite widened_value,L. now destruct sg.
    - unfold extend. destruct (packed l) as [[tp sg]|] eqn:E; [apply extended_length|].
      unfold bytes in L. now rewrite E in L.
  Qed.
End Payload.
