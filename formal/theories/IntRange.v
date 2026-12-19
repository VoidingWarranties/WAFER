(* SPDX-License-Identifier: Apache-2.0 *)
(* Float-to-integer conversion first truncates towards zero. Only
   then is the integer compared to the destination bounds. *)
From Sable Require Export Truncate DivPath.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module IntRange.
  Local Open Scope Z_scope.
  Module I:=WasmWord.
  Module T:=Truncate.
  Module B:=FloatFields.
  Definition lower w (u:bool):=if u then 0 else -Z.of_N (I.half w).
  Definition upper w (u:bool):=if u then Z.of_N (I.modulus w)-1 else Z.of_N (I.half w)-1.
  Definition fits w u z:=(z >=? lower w u) && (z <=? upper w u).
  Definition check w u z:=if fits w u z then ok (I.pack w z) else failed 3.
  Definition code (u:bool):=Some (if u then SX_U else SX_S).
  Definition outcome src w u a:=
    if B.special src a then failed 3 else check w u (T.integer src a).
  Definition inst src w u:=BI_cvtop (I.ty w) CVO_convert (W.ty src) (code u).
  Lemma range w u z : fits w u z=true <-> lower w u<=z<=upper w u.
  Proof. unfold fits. rewrite andb_true_iff,Z.geb_le,Z.leb_le. tauto. Qed.
  Lemma zero w u : fits w u 0=true.
  Proof. destruct w,u;reflexivity. Qed.
  Lemma large w u b v : 2^64<=v -> fits w u (T.signed b v)=false.
  Proof.
    intro L. destruct (fits w u (T.signed b v)) eqn:H;[|reflexivity].
    pose proof (I.capped w) as C. rewrite I.twice in C.
    apply range in H. destruct u,b;
      cbv [lower upper T.signed SpecFloat.cond_Zopp] in H;rewrite ?I.twice in H;lia.
  Qed.
  Lemma small w u b a : fits w u (T.signed b (Z.of_N a))=true -> (a<I.modulus w)%N.
  Proof.
    rewrite range. pose proof (I.pos w) as P. rewrite I.twice in P. rewrite I.twice. destruct u,b;
      cbv [lower upper T.signed SpecFloat.cond_Zopp];rewrite ?I.twice;lia.
  Qed.
  Definition result w u (t:option Z):=
    match t with None=>None|Some z=>if fits w u z then Some (I.pack w z) else None end.

  Definition to64 u:=Wasm_float.Float64.to_int_range i64m
    (lower true u) (upper true u).
  Definition to32 u:=Wasm_float.Float64.to_int_range i32m
    (lower false u) (upper false u).
  Definition via (w u:bool) (t:option Z) :=
    if w then option_map VAL_int64 (ssrfun.Option.bind (to64 u) t)
    else option_map VAL_int32 (ssrfun.Option.bind (to32 u) t).
  Lemma via_result w u t : via w u t=result w u t.
  Proof.
    destruct w,t as [z|];try reflexivity;unfold via,result;
      unfold ssrfun.Option.bind,ssrfun.Option.apply;cbv beta iota;
      unfold to64,to32,Wasm_float.Float64.to_int_range, fits;
      destruct (_ && _)%bool;reflexivity.
  Qed.
  Lemma limits :
    Wasm_int.Int64.min_signed=lower true false /\
    Wasm_int.Int32.min_signed=lower false false /\
    Wasm_int.Int64.max_signed=upper true false /\
    Wasm_int.Int32.max_signed=upper false false /\
    Wasm_int.Int64.max_unsigned=upper true true /\
    Wasm_int.Int32.max_unsigned=upper false true.
  Proof. repeat split;vm_compute;reflexivity. Qed.
  Lemma semantics src w u a :
    cvt (I.ty w) (code u) (W.val src a)=result w u (IEEE754_extra.ZofB _ _ a).
  Proof.
    destruct limits as [X [Y0 [U [V [P Q]]]]].
    rewrite <-via_result. destruct src.
    1:replace (IEEE754_extra.ZofB _ _ a) with (Wasm_float.Float64.trunco a)
        by apply Wasm_float.Float64.trunco_is_ZofB.
    2:replace (IEEE754_extra.ZofB _ _ a) with (Wasm_float.Float32.trunco a)
        by apply Wasm_float.Float32.trunco_is_ZofB.
    all:destruct w,u;cbv beta iota delta [cvt cvt_i64 cvt_i32 I.ty code W.val via to64 to32
        Wasm_float.float_ui64_trunc Wasm_float.float_ui32_trunc Wasm_float.float_si64_trunc
        Wasm_float.float_si32_trunc f64m f64r f32m f32r Wasm_float.mixin
        Wasm_float.Float64.class Wasm_float.Float64.Tmixin Wasm_float.Float64.cT
        Wasm_float.Float64.ui64_trunc Wasm_float.Float64.ui32_trunc
        Wasm_float.Float64.si64_trunc Wasm_float.Float64.si32_trunc
        Wasm_float.Float32.class Wasm_float.Float32.Tmixin Wasm_float.Float32.cT
        Wasm_float.Float32.ui64_trunc Wasm_float.Float32.ui32_trunc
        Wasm_float.Float32.si64_trunc Wasm_float.Float32.si32_trunc];
        rewrite ?X,?Y0,?U,?V,?P,?Q;reflexivity.
  Qed.

  Theorem reduces src w u a :
    reduce_simple (NumericInstruction.code (one (W.val src a)) (inst src w u))
       (out (outcome src w u a)).
  Proof.
    pose proof (semantics src w u a) as K. rewrite T.bridge in K.
    unfold outcome. assert (G:types_agree (W.ty src) (W.val src a)=true) by
      (destruct src;reflexivity).
    destruct (B.special src a);[apply rs_convert_failure;assumption|].
    unfold check,result in *. destruct (fits w u (T.integer src a));
      [apply rs_convert_success|apply rs_convert_failure];assumption.
  Qed.
End IntRange.
