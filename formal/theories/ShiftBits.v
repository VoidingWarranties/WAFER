(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export PermutationBits.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations WasmWord PermutationBits.
Module ShiftBits.
  Local Open Scope Z_scope.
  Definition code k := Binop_i (match k with
    | Shl=>BOI_shl | ShrS=>BOI_shr SX_S | ShrU=>BOI_shr SX_U
    | RotL=>BOI_rotl | RotR=>BOI_rotr end).
  Definition eval32 k := match k with
    | Shl=>W32.ishl | ShrS=>W32.ishr_s | ShrU=>W32.ishr_u
    | RotL=>W32.rol | RotR=>W32.ror end.
  Lemma amount32 y :
    W32.unsigned (W32.shift_count y)=W32.unsigned y mod W32.zwordsize.
  Proof.
    unfold W32.shift_count. rewrite W32.unsigned_repr;[reflexivity|].
    change (0<=W32.unsigned y mod 32<=2^32-1).
    pose proof (Z.mod_pos_bound (W32.unsigned y) 32 ltac:(lia)). lia.
  Qed.
  Lemma bits32 k x y :
    agree W32.zwordsize (W32.testbit (eval32 k x y))
      (pick W32.zwordsize k (W32.unsigned y mod W32.zwordsize) (W32.testbit x)).
  Proof.
    intros i I. destruct k;cbv beta iota zeta delta [pick eval32 W32.ishl W32.ishr_s W32.ishr_u].
    - rewrite W32.bits_shl,amount32 by exact I.
      destruct (Coqlib.zlt _ _),(Z.ltb_spec i (W32.unsigned y mod W32.zwordsize));try lia;reflexivity.
    - rewrite W32.bits_shr,amount32 by exact I.
      f_equal. destruct (Coqlib.zlt _ _);lia.
    - rewrite W32.bits_shru,amount32 by exact I.
      destruct (Coqlib.zlt _ _),(Z.ltb_spec (i+W32.unsigned y mod W32.zwordsize) W32.zwordsize);try lia;reflexivity.
    - now rewrite W32.bits_rol,Zminus_mod_idemp_r by exact I.
    - now rewrite W32.bits_ror,Zplus_mod_idemp_r by exact I.
  Qed.

  Definition eval64 k := match k with
    | Shl=>W64.ishl | ShrS=>W64.ishr_s | ShrU=>W64.ishr_u
    | RotL=>W64.rol | RotR=>W64.ror end.
  Lemma amount64 y :
    W64.unsigned (W64.shift_count y)=W64.unsigned y mod W64.zwordsize.
  Proof.
    unfold W64.shift_count. rewrite W64.unsigned_repr;[reflexivity|].
    change (0<=W64.unsigned y mod 64<=2^64-1).
    pose proof (Z.mod_pos_bound (W64.unsigned y) 64 ltac:(lia)). lia.
  Qed.
  Lemma bits64 k x y :
    agree W64.zwordsize (W64.testbit (eval64 k x y))
      (pick W64.zwordsize k (W64.unsigned y mod W64.zwordsize) (W64.testbit x)).
  Proof.
    intros i I. destruct k;cbv beta iota zeta delta [pick eval64 W64.ishl W64.ishr_s W64.ishr_u].
    - rewrite W64.bits_shl,amount64 by exact I.
      destruct (Coqlib.zlt _ _),(Z.ltb_spec i (W64.unsigned y mod W64.zwordsize));try lia;reflexivity.
    - rewrite W64.bits_shr,amount64 by exact I.
      f_equal. destruct (Coqlib.zlt _ _);lia.
    - rewrite W64.bits_shru,amount64 by exact I.
      destruct (Coqlib.zlt _ _),(Z.ltb_spec (i+W64.unsigned y mod W64.zwordsize) W64.zwordsize);try lia;reflexivity.
    - now rewrite W64.bits_rol,Zminus_mod_idemp_r by exact I.
    - now rewrite W64.bits_ror,Zplus_mod_idemp_r by exact I.
  Qed.
  Definition eval (w:bool) : kind->int w->int w->int w :=
    match w as q return kind->int q->int q->int q with
    | true=>eval64 | false=>eval32 end.
  Definition amount w y := (y mod WasmWord.width w)%N.
  Theorem bits w k x y :
    agree (width w) (view (raw w (eval w k x y)))
      (pick (width w) k (Z.of_N (amount w (raw w y))) (view (raw w x))).
  Proof.
    unfold view,amount. rewrite N2Z.inj_mod. destruct w;
      [rewrite !raw64;exact (bits64 k x y)|rewrite !raw32;exact (bits32 k x y)].
  Qed.
  Lemma wasm w k a b : app_binop (code k) (val w a) (val w b)=Some (val w (eval w k a b)).
  Proof. destruct w,k;reflexivity. Qed.
End ShiftBits.
