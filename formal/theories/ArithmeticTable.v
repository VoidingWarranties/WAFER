(* SPDX-License-Identifier: Apache-2.0 *)
(* All 123 numeric opcodes in binary order. Each table row must be
   discharged by the instruction theorem for that exact byte. *)
From Sable Require Export ArithmeticRow Multiply.
From Coq Require Import List Bool NArith Lia.
Import ListNotations ArithmeticRow NumericInstruction.
Module ArithmeticTable.
  Local Open Scope N_scope.
  Definition proven (e:N*row) := covers (fst e) (snd e).

  Definition g69 := [
    (0x45, describe true T_i32 T_i32 (BI_testop T_i32 TO_eqz) 2);
    (0x46, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i ROI_eq)) 3);
    (0x47, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i ROI_ne)) 3);
    (0x48, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_lt SX_S))) 3);
    (0x49, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_lt SX_U))) 3);
    (0x4a, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_gt SX_S))) 3);
    (0x4b, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_gt SX_U))) 3);
    (0x4c, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_le SX_S))) 3);
    (0x4d, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_le SX_U))) 3);
    (0x4e, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_ge SX_S))) 3);
    (0x4f, describe false T_i32 T_i32 (BI_relop T_i32 (Relop_i (ROI_ge SX_U))) 3)].
  Lemma g69_ok : Forall proven g69.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (Bitwise.eqz false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false ROI_eq)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false ROI_ne)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_lt SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_lt SX_U))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_gt SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_gt SX_U))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_le SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_le SX_U))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_ge SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons false (ROI_ge SX_U))|].
    constructor.
  Qed.

  Definition g80 := [
    (0x50, describe true T_i64 T_i32 (BI_testop T_i64 TO_eqz) 2);
    (0x51, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i ROI_eq)) 3);
    (0x52, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i ROI_ne)) 3);
    (0x53, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_lt SX_S))) 3);
    (0x54, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_lt SX_U))) 3);
    (0x55, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_gt SX_S))) 3);
    (0x56, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_gt SX_U))) 3);
    (0x57, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_le SX_S))) 3);
    (0x58, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_le SX_U))) 3);
    (0x59, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_ge SX_S))) 3);
    (0x5a, describe false T_i64 T_i32 (BI_relop T_i64 (Relop_i (ROI_ge SX_U))) 3)].
  Lemma g80_ok : Forall proven g80.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (Bitwise.eqz true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true ROI_eq)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true ROI_ne)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_lt SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_lt SX_U))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_gt SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_gt SX_U))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_le SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_le SX_U))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_ge SX_S))|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerCompare.comparisons true (ROI_ge SX_U))|].
    constructor.
  Qed.

  Definition g91 := [
    (0x5b, describe false T_f32 T_i32 (BI_relop T_f32 (Relop_f ROF_eq)) 2);
    (0x5c, describe false T_f32 T_i32 (BI_relop T_f32 (Relop_f ROF_ne)) 2);
    (0x5d, describe false T_f32 T_i32 (BI_relop T_f32 (Relop_f ROF_lt)) 2);
    (0x5e, describe false T_f32 T_i32 (BI_relop T_f32 (Relop_f ROF_gt)) 2);
    (0x5f, describe false T_f32 T_i32 (BI_relop T_f32 (Relop_f ROF_le)) 2);
    (0x60, describe false T_f32 T_i32 (BI_relop T_f32 (Relop_f ROF_ge)) 2)].
  Lemma g91_ok : Forall proven g91.
  Proof.
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation false ROF_eq)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation false ROF_ne)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation false ROF_lt)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation false ROF_gt)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation false ROF_le)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation false ROF_ge)|].
    constructor.
  Qed.

  Definition g97 := [
    (0x61, describe false T_f64 T_i32 (BI_relop T_f64 (Relop_f ROF_eq)) 2);
    (0x62, describe false T_f64 T_i32 (BI_relop T_f64 (Relop_f ROF_ne)) 2);
    (0x63, describe false T_f64 T_i32 (BI_relop T_f64 (Relop_f ROF_lt)) 2);
    (0x64, describe false T_f64 T_i32 (BI_relop T_f64 (Relop_f ROF_gt)) 2);
    (0x65, describe false T_f64 T_i32 (BI_relop T_f64 (Relop_f ROF_le)) 2);
    (0x66, describe false T_f64 T_i32 (BI_relop T_f64 (Relop_f ROF_ge)) 2)].
  Lemma g97_ok : Forall proven g97.
  Proof.
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation true ROF_eq)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation true ROF_ne)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation true ROF_lt)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation true ROF_gt)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation true ROF_le)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatCompare.relation true ROF_ge)|].
    constructor.
  Qed.

  Definition g103 := [
    (0x67, describe true T_i32 T_i32 (BI_unop T_i32 (Unop_i UOI_clz)) 35);
    (0x68, describe true T_i32 T_i32 (BI_unop T_i32 (Unop_i UOI_ctz)) 35);
    (0x69, describe true T_i32 T_i32 (BI_unop T_i32 (Unop_i UOI_popcnt)) 35);
    (0x6a, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_add)) 3);
    (0x6b, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_sub)) 3);
    (0x6c, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_mul)) 34);
    (0x6d, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i (BOI_div SX_S))) 38);
    (0x6e, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i (BOI_div SX_U))) 38);
    (0x6f, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i (BOI_rem SX_S))) 38);
    (0x70, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i (BOI_rem SX_U))) 38);
    (0x71, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_and)) 2);
    (0x72, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_or)) 2);
    (0x73, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_xor)) 2);
    (0x74, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_shl)) 34);
    (0x75, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i (BOI_shr SX_S))) 34);
    (0x76, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i (BOI_shr SX_U))) 34);
    (0x77, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_rotl)) 34);
    (0x78, describe false T_i32 T_i32 (BI_binop T_i32 (Binop_i BOI_rotr)) 34)].
  Lemma g103_ok : Forall proven g103.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (CountClock.counting false ScanBits.Leading)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (CountClock.counting false ScanBits.Trailing)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (CountClock.counting false ScanBits.Population)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerAdd.arithmetic false false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerAdd.arithmetic false true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Multiply.multiplication false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division false true false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division false false false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division false true true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division false false true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Bitwise.logic false Bitwise.And)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Bitwise.logic false Bitwise.Or)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Bitwise.logic false Bitwise.Xor)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting false PermutationBits.Shl)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting false PermutationBits.ShrS)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting false PermutationBits.ShrU)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting false PermutationBits.RotL)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting false PermutationBits.RotR)|].
    constructor.
  Qed.

  Definition g121 := [
    (0x79, describe true T_i64 T_i64 (BI_unop T_i64 (Unop_i UOI_clz)) 67);
    (0x7a, describe true T_i64 T_i64 (BI_unop T_i64 (Unop_i UOI_ctz)) 67);
    (0x7b, describe true T_i64 T_i64 (BI_unop T_i64 (Unop_i UOI_popcnt)) 67);
    (0x7c, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_add)) 3);
    (0x7d, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_sub)) 3);
    (0x7e, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_mul)) 66);
    (0x7f, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i (BOI_div SX_S))) 70);
    (0x80, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i (BOI_div SX_U))) 70);
    (0x81, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i (BOI_rem SX_S))) 70);
    (0x82, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i (BOI_rem SX_U))) 70);
    (0x83, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_and)) 2);
    (0x84, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_or)) 2);
    (0x85, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_xor)) 2);
    (0x86, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_shl)) 66);
    (0x87, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i (BOI_shr SX_S))) 66);
    (0x88, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i (BOI_shr SX_U))) 66);
    (0x89, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_rotl)) 66);
    (0x8a, describe false T_i64 T_i64 (BI_binop T_i64 (Binop_i BOI_rotr)) 66)].
  Lemma g121_ok : Forall proven g121.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (CountClock.counting true ScanBits.Leading)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (CountClock.counting true ScanBits.Trailing)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (CountClock.counting true ScanBits.Population)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerAdd.arithmetic true false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (IntegerAdd.arithmetic true true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Multiply.multiplication true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division true true false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division true false false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division true true true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (DivSpec.division true false true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Bitwise.logic true Bitwise.And)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Bitwise.logic true Bitwise.Or)|].
    constructor;[unfold proven;cbn [fst snd];two_args (Bitwise.logic true Bitwise.Xor)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting true PermutationBits.Shl)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting true PermutationBits.ShrS)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting true PermutationBits.ShrU)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting true PermutationBits.RotL)|].
    constructor;[unfold proven;cbn [fst snd];two_args (ShiftClock.shifting true PermutationBits.RotR)|].
    constructor.
  Qed.

  Definition g139 := [
    (0x8b, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_abs)) 2);
    (0x8c, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_neg)) 2);
    (0x8d, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_ceil)) 193);
    (0x8e, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_floor)) 193);
    (0x8f, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_trunc)) 193);
    (0x90, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_nearest)) 193);
    (0x91, describe true T_f32 T_f32 (BI_unop T_f32 (Unop_f UOF_sqrt)) 128);
    (0x92, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_add)) 195);
    (0x93, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_sub)) 195);
    (0x94, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_mul)) 257);
    (0x95, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_div)) 257);
    (0x96, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_min)) 2);
    (0x97, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_max)) 2);
    (0x98, describe false T_f32 T_f32 (BI_binop T_f32 (Binop_f BOF_copysign)) 2)].
  Lemma g139_ok : Forall proven g139.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatSign.absolute false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatSign.negate false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding false IntegralReal.ceil_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding false IntegralReal.floor_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding false IntegralReal.trunc_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding false IntegralReal.nearest_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatRoot.root false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatAdd.arithmetic false false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatAdd.arithmetic false true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMulDiv.arithmetic false true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMulDiv.arithmetic false false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMin.min_max false false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMin.min_max false true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatSign.copysign false)|].
    constructor.
  Qed.

  Definition g153 := [
    (0x99, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_abs)) 2);
    (0x9a, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_neg)) 2);
    (0x9b, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_ceil)) 193);
    (0x9c, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_floor)) 193);
    (0x9d, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_trunc)) 193);
    (0x9e, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_nearest)) 193);
    (0x9f, describe true T_f64 T_f64 (BI_unop T_f64 (Unop_f UOF_sqrt)) 128);
    (0xa0, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_add)) 195);
    (0xa1, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_sub)) 195);
    (0xa2, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_mul)) 257);
    (0xa3, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_div)) 257);
    (0xa4, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_min)) 2);
    (0xa5, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_max)) 2);
    (0xa6, describe false T_f64 T_f64 (BI_binop T_f64 (Binop_f BOF_copysign)) 2)].
  Lemma g153_ok : Forall proven g153.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatSign.absolute true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatSign.negate true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding true IntegralReal.ceil_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding true IntegralReal.floor_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding true IntegralReal.trunc_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (IntegralOp.rounding true IntegralReal.nearest_)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatRoot.root true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatAdd.arithmetic true false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatAdd.arithmetic true true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMulDiv.arithmetic true true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMulDiv.arithmetic true false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMin.min_max true false)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatMin.min_max true true)|].
    constructor;[unfold proven;cbn [fst snd];two_args (FloatSign.copysign true)|].
    constructor.
  Qed.

  Definition g167 := [
    (0xa7, describe true T_i64 T_i32 (BI_cvtop T_i32 CVO_convert T_i64 (Some SX_U)) 2);
    (0xa8, describe true T_f32 T_i32 (BI_cvtop T_i32 CVO_convert T_f32 (Some SX_S)) 66);
    (0xa9, describe true T_f32 T_i32 (BI_cvtop T_i32 CVO_convert T_f32 (Some SX_U)) 66);
    (0xaa, describe true T_f64 T_i32 (BI_cvtop T_i32 CVO_convert T_f64 (Some SX_S)) 66);
    (0xab, describe true T_f64 T_i32 (BI_cvtop T_i32 CVO_convert T_f64 (Some SX_U)) 66);
    (0xac, describe true T_i32 T_i64 (BI_cvtop T_i64 CVO_convert T_i32 (Some SX_S)) 2);
    (0xad, describe true T_i32 T_i64 (BI_cvtop T_i64 CVO_convert T_i32 (Some SX_U)) 2);
    (0xae, describe true T_f32 T_i64 (BI_cvtop T_i64 CVO_convert T_f32 (Some SX_S)) 66);
    (0xaf, describe true T_f32 T_i64 (BI_cvtop T_i64 CVO_convert T_f32 (Some SX_U)) 66);
    (0xb0, describe true T_f64 T_i64 (BI_cvtop T_i64 CVO_convert T_f64 (Some SX_S)) 66);
    (0xb1, describe true T_f64 T_i64 (BI_cvtop T_i64 CVO_convert T_f64 (Some SX_U)) 66)].
  Lemma g167_ok : Forall proven g167.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.wrap)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion false false false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion false false true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion true false false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion true false true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.extend_signed)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.extend_unsigned)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion false true false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion false true true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion true true false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FloatTrunc.conversion true true true)|].
    constructor.
  Qed.

  Definition g178 := [
    (0xb2, describe true T_i32 T_f32 (BI_cvtop T_f32 CVO_convert T_i32 (Some SX_S)) 131);
    (0xb3, describe true T_i32 T_f32 (BI_cvtop T_f32 CVO_convert T_i32 (Some SX_U)) 131);
    (0xb4, describe true T_i64 T_f32 (BI_cvtop T_f32 CVO_convert T_i64 (Some SX_S)) 131);
    (0xb5, describe true T_i64 T_f32 (BI_cvtop T_f32 CVO_convert T_i64 (Some SX_U)) 131);
    (0xb6, describe true T_f64 T_f32 (BI_cvtop T_f32 CVO_convert T_f64 None) 130);
    (0xb7, describe true T_i32 T_f64 (BI_cvtop T_f64 CVO_convert T_i32 (Some SX_S)) 131);
    (0xb8, describe true T_i32 T_f64 (BI_cvtop T_f64 CVO_convert T_i32 (Some SX_U)) 131);
    (0xb9, describe true T_i64 T_f64 (BI_cvtop T_f64 CVO_convert T_i64 (Some SX_S)) 131);
    (0xba, describe true T_i64 T_f64 (BI_cvtop T_f64 CVO_convert T_i64 (Some SX_U)) 131)].
  Lemma g178_ok : Forall proven g178.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion false false false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion false false true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion true false false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion true false true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (Resize.conversion true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion false true false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion false true true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion true true false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (FromInteger.conversion true true true)|].
    constructor.
  Qed.

  Definition g187 := [
    (0xbb, describe true T_f32 T_f64 (BI_cvtop T_f64 CVO_convert T_f32 None) 130);
    (0xbc, describe true T_f32 T_i32 (BI_cvtop T_i32 CVO_reinterpret T_f32 None) 2);
    (0xbd, describe true T_f64 T_i64 (BI_cvtop T_i64 CVO_reinterpret T_f64 None) 2);
    (0xbe, describe true T_i32 T_f32 (BI_cvtop T_f32 CVO_reinterpret T_i32 None) 2);
    (0xbf, describe true T_i64 T_f64 (BI_cvtop T_f64 CVO_reinterpret T_i64 None) 2)].
  Lemma g187_ok : Forall proven g187.
  Proof.
    constructor;[unfold proven;cbn [fst snd];one_arg (Resize.conversion false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.reinterpret false false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.reinterpret true false)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.reinterpret false true)|].
    constructor;[unfold proven;cbn [fst snd];one_arg (WordConversion.reinterpret true true)|].
    constructor.
  Qed.

  Definition entries := g69++g80++g91++g97++g103++g121++g139++g153++g167++g178++g187.
  Lemma all_rows : Forall proven entries.
  Proof. unfold entries. rewrite !Forall_app. repeat split;auto using g69_ok,g80_ok,g91_ok,g97_ok,g103_ok,g121_ok,g139_ok,g153_ok,g167_ok,g178_ok,g187_ok. Qed.
  Lemma codes : map fst entries = map N.of_nat (seq 69 123).
  Proof. reflexivity. Qed.
End ArithmeticTable.
