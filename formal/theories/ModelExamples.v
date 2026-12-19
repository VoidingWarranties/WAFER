(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Export List ZArith Bool NArith Strings.Byte.
From Wasm Require Export datatypes operations.
From compcert Require Export Floats Integers.
Import ListNotations.
Module ModelExamples.
Open Scope Z_scope.
Definition x32 z := Wasm_int.int_of_Z i32m z.
Definition x64 z := Wasm_int.int_of_Z i64m z.
Definition eval32 op a b := option_map (Wasm_int.Z_of_uint i32m)
  (@app_binop_i i32t op (x32 a) (x32 b)).
Definition eval64 op a b := option_map (Wasm_int.Z_of_uint i64m)
  (@app_binop_i i64t op (x64 a) (x64 b)).
(* Counts at the word boundary and the signed remainder control. *)
Definition probe := [
 eval32 BOI_shl 3 32;eval32 (BOI_shr SX_U) 1 32;
 eval32 (BOI_shr SX_S) (-2) 32;eval32 BOI_rotl 1 32;
 eval64 BOI_shl 3 64;eval64 (BOI_shr SX_U) 2 64;
 eval64 (BOI_shr SX_S) (-4) 64;eval64 BOI_rotr 2 64;
 eval32 (BOI_div SX_S) (-7) 2;eval32 (BOI_rem SX_S) (-7) 2].
Definition fl (x:Z) : float32 := Float32.of_bits (Int.repr x).
Definition db (x:Z) : float := Float.of_bits (Int64.repr x).
Definition bits32 (x: float32) := Int.unsigned (Float32.to_bits x).
Definition bits64 (x: float) := Int64.unsigned (Float.to_bits x).
(* sqrt(-0), -1 / +0, nearest(-0.5), copysign(sNaN, -0). *)
Definition corner :=
  [bits32 (Wasm_float.float_sqrt f32m (fl 2147483648));
   bits32 (Wasm_float.float_div f32m (fl 3212836864) (fl 0));
   bits32 (Wasm_float.float_nearest f32m (fl 3204448256));
   bits32 (Wasm_float.float_copysign f32m (fl 2139095041) (fl 2147483648))].
(* i32.trunc_f32_s(-1.0) and i64.trunc_f64_s(2^31). *)
Definition ints := [option_map (Wasm_int.Z_of_uint i32m) (cvt_i32 (Some SX_S) (VAL_float32 (fl 3212836864)));
    option_map (Wasm_int.Z_of_uint i64m) (cvt_i64 (Some SX_S) (VAL_float64 (db 4746794007248502784)))].
Definition pack8 := common.Memdata.decode_int (sign_extend SX_S 4 [Integers.Byte.repr 128]).
End ModelExamples.
