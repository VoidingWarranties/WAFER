(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import ModelExamples.
Import ListNotations ModelExamples.
From Coq Require Import Lia.
Module ModelReview.
  Local Open Scope Z_scope.

  Example corrected :
    probe = map (@Some Z) [3;1;4294967294;1;3;2;18446744073709551612;2;4294967293;4294967295] /\
    pack8 = 4294967168 /\
    ints = [Some 4294967295;Some 2147483648] /\
    corner = [2147483648;4286578688;2147483648;4286578689] /\
    bits32 (Wasm_float.float_copysign f32m (fl 2139095042) (fl 2147483648)) = 4286578690.
  Proof. vm_compute. repeat split. Qed.

  Module W := Wasm_int.Int32.
  Module L := Wasm_int.Int64.
  Module S := Wasm_float.Float32.
  Module D := Wasm_float.Float64.

  Lemma mask32 x : W.unsigned (W.shift_count x) = W.unsigned x mod 32.
  Proof.
    unfold W.shift_count. rewrite W.unsigned_repr; [reflexivity|].
    change (0 <= W.unsigned x mod 32 <= 4294967295).
    pose proof (Z.mod_pos_bound (W.unsigned x) 32). lia.
  Qed.
  Lemma mask64 x : L.unsigned (L.shift_count x) = L.unsigned x mod 64.
  Proof.
    unfold L.shift_count. rewrite L.unsigned_repr; [reflexivity|].
    change (0 <= L.unsigned x mod 64 <= 18446744073709551615).
    pose proof (Z.mod_pos_bound (L.unsigned x) 64). lia.
  Qed.
  Theorem permitted32 xs :
    S.is_canonical (S.nans xs) = true /\ S.is_arithmetic (S.nans xs) = true /\
    bits32 (S.nans xs) = 2143289344.
  Proof. repeat split. Qed.
  Theorem permitted64 xs :
    D.is_canonical (D.nans xs) = true /\ D.is_arithmetic (D.nans xs) = true /\
    bits64 (D.nans xs) = 9221120237041090560.
  Proof. repeat split. Qed.

  Theorem payload32 x y :
    let z := Wasm_float.float_copysign f32m x y in
    S.sign z = S.sign y /\ S.set_sign (S.sign x) z = x.
  Proof. destruct x; split; reflexivity. Qed.
  Theorem payload64 x y :
    let z := Wasm_float.float_copysign f64m x y in
    D.sign z = D.sign y /\ D.set_sign (D.sign x) z = x.
  Proof. destruct x; split; reflexivity. Qed.

  (* An explicit mathematical meaning for little-endian extension. *)
  Definition radix (n:nat) : Z := two_p (Z.of_nat n * 8).
  Lemma step n : radix (Datatypes.S n) = radix n * 256.
  Proof.
    unfold radix. rewrite !two_p_equiv,Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat n)*8) with (Z.of_nat n*8 + 8) by lia.
    rewrite Z.pow_add_r by lia. reflexivity.
  Qed.
  Lemma append a b :
    Memdata.decode_int (a++b) = Memdata.decode_int a +
      Memdata.decode_int b * radix (Datatypes.length a).
  Proof. exact (Memdata.int_of_bytes_append b a). Qed.
  Lemma fill_bytes f bs n :
    bytes_takefill f (Datatypes.length bs+n) bs = bs ++ repeat f n.
  Proof.
    induction bs; cbn [Datatypes.length Nat.add bytes_takefill].
    - induction n; [reflexivity|]. now simpl; rewrite IHn.
    - now rewrite IHbs.
  Qed.
  Lemma zeros n : Memdata.decode_int (repeat (Byte.repr 0) n) = 0.
  Proof.
    induction n; [reflexivity|].
    change (0 + Memdata.decode_int (repeat (Byte.repr 0) n) * 256 = 0). lia.
  Qed.
  Lemma ones n : Memdata.decode_int (repeat Byte.mone n) = radix n - 1.
  Proof.
    induction n; [reflexivity|]. rewrite step.
    change (255 + Memdata.decode_int (repeat Byte.mone n) * 256 = radix n * 256 - 1).
    lia.
  Qed.
  Lemma byte_high b : Z.testbit (Byte.unsigned b) 7 = (128 <=? Byte.unsigned b).
  Proof.
    rewrite Z.testbit_eqb by lia.
    change ((Byte.unsigned b / 128 mod 2 =? 1) = (128 <=? Byte.unsigned b)).
    pose proof (Byte.unsigned_range b) as H. change (0 <= Byte.unsigned b < 256) in H.
    apply Bool.eq_true_iff_eq. rewrite Z.eqb_eq,Z.leb_le.
    pose proof (Z.div_mod (Byte.unsigned b) 128 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Byte.unsigned b) 128 ltac:(lia)).
    rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma high bs :
    Z.testbit (Byte.unsigned (List.last bs (Byte.repr 0))) 7 =
    (radix (Datatypes.length bs) <=? 2 * Memdata.decode_int bs).
  Proof.
    induction bs as [|b bs IH] using rev_ind; [reflexivity|].
    rewrite last_last, byte_high, app_length, Nat.add_1_r, step, append.
    change (Memdata.decode_int [b]) with (Byte.unsigned b + 0*256).
    pose proof (Memdata.int_of_bytes_range bs).
    change (0 <= Memdata.decode_int bs < radix (Datatypes.length bs)) in H.
    apply Bool.eq_true_iff_eq. rewrite !Z.leb_le. nia.
  Qed.
  Theorem extended s bs n :
    let width := Datatypes.length bs in
    let x := Memdata.decode_int bs in
    Memdata.decode_int (sign_extend s (width+n) bs) =
      x + (if (match s with SX_S => true | SX_U => false end) &&
               (radix width <=? 2*x)
           then (radix n - 1) * radix width else 0).
  Proof.
    cbv zeta. unfold sign_extend.
    change (BinInt.Z.of_nat 7) with 7.
    rewrite high,fill_bytes,append. destruct s; destruct (_ <=? _); cbn [andb];
      (rewrite zeros || rewrite ones); ring.
  Qed.

  Definition signed {T:Type} (to_word:Z->T) (b:Z) (z:option Z) :=
    match z with
    | Some x => if (x >=? - b) && (x <=? b - 1) then Some (to_word x) else None
    | None => None
    end.
  Theorem to_signed32 x :
    let z := IEEE754_extra.ZofB Wasm_float.FloatSize32.prec Wasm_float.FloatSize32.emax x in
    cvt_i32 (Some SX_S) (VAL_float32 x) = signed x32 (2^31) z /\
    cvt_i64 (Some SX_S) (VAL_float32 x) = signed x64 (2^63) z.
  Proof.
    cbv zeta. rewrite <- (S.trunco_is_ZofB x).
    change (S.si32_trunc x = signed x32 (2^31) (S.trunco x) /\
            S.si64_trunc x = signed x64 (2^63) (S.trunco x)).
    unfold S.si32_trunc,S.si64_trunc. destruct (S.trunco x); split; reflexivity.
  Qed.
  Theorem to_signed64 x :
    let z := IEEE754_extra.ZofB Wasm_float.FloatSize64.prec Wasm_float.FloatSize64.emax x in
    cvt_i32 (Some SX_S) (VAL_float64 x) = signed x32 (2^31) z /\
    cvt_i64 (Some SX_S) (VAL_float64 x) = signed x64 (2^63) z.
  Proof.
    cbv zeta. rewrite <- (D.trunco_is_ZofB x).
    change (D.si32_trunc x = signed x32 (2^31) (D.trunco x) /\
            D.si64_trunc x = signed x64 (2^63) (D.trunco x)).
    unfold D.si32_trunc,D.si64_trunc. destruct (D.trunco x); split; reflexivity.
  Qed.
End ModelReview.
