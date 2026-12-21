(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import ModelExamples.
Import ListNotations ModelExamples.
Open Scope Z_scope.

(* Replay with only the proof-porting patch, in an isolated load path. *)

Example shift_results :
  probe = map (@Some Z) [0;0;4294967295;1;0;0;18446744073709551615;2;4294967293;4294967295].
Proof. vm_compute. reflexivity. Qed.
Example packed_sign : pack8 = 128. Proof. vm_compute. reflexivity. Qed.
Example both_signed : ints = [None;None]. Proof. vm_compute. reflexivity. Qed.
Example sqrt_minus_zero :
  Wasm_float.Float32.is_nan (Wasm_float.float_sqrt f32m (fl 2147483648)) = true.
Proof. change (Wasm_float.Float32.is_nan (Wasm_float.Float32.nans nil) = true).
apply Wasm_float.Float32.nans_is_nan. Qed.
Example lost_payload :
  Wasm_float.float_copysign f32m (fl 2139095041) (fl 2147483648) =
  Wasm_float.float_copysign f32m (fl 2139095042) (fl 2147483648).
Proof. reflexivity. Qed.
Example div_by_zero :
  bits32 (Wasm_float.float_div f32m (fl 3212836864) (fl 0)) = 2139095040.
Proof. vm_compute. reflexivity. Qed.
Example tie : bits32 (Wasm_float.float_nearest f32m (fl 3204448256)) = 0.
Proof. vm_compute. reflexivity. Qed.
