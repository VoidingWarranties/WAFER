(* SPDX-License-Identifier: Apache-2.0 *)
(* IEEE binary32 and binary64. Even for subnormals, the unsigned
   magnitude word is affine in the canonical mantissa and exponent. *)
From WAFER Require Export WasmWord.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Words.
Module FloatWord.
  Module W:=WasmWord.
  Local Open Scope Z_scope.
  Definition mw (w:bool) := if w then 52 else 23.
  Definition ew (w:bool) := if w then 11 else 8.
  Definition prec w := mw w+1.
  Definition emax w := 2^(ew w-1).
  Definition emin w := 3-emax w-prec w.
  Definition bias w := emax w-1.
  Definition unit w := 2^mw w.
  Definition special w := 2^ew w-1.
  Definition inf w := special w*unit w.
  Definition half w := 2^ew w*unit w.
  Definition t w:=Binary.binary_float (prec w) (emax w).
  Definition val (w:bool) : t w -> value :=
    match w as b return t b->value with true=>VAL_float64 | false=>VAL_float32 end.
  Definition ty (w:bool) := if w then T_f64 else T_f32.
  Definition raw w (a:t w):=Linear.raw (val w a).
  Definition sign w (a:t w):=Binary.Bsign _ _ a.
  Definition nan w (a:t w):=Binary.is_nan _ _ a.
  Definition zero w (s:bool):t w:=Binary.B754_zero _ _ s.
  Definition infinity w (s:bool):t w:=Binary.B754_infinity _ _ s.
  Definition finite w s m e prf:t w:=Binary.B754_finite _ _ s m e prf.
  Definition qnan (w:bool):t w:=
    match w as b return t b with
    | true=>Wasm_float.Float64.canonical_nan false
    | false=>Wasm_float.Float32.canonical_nan false end.
  Definition signed w s (a:t w) : t w :=
    match a with
    | @Binary.B754_zero _ _ _=>zero w s
    | @Binary.B754_infinity _ _ _=>infinity w s
    | @Binary.B754_nan _ _ _ p prf=>Binary.B754_nan _ _ s p prf
    | @Binary.B754_finite _ _ _ m e prf=>finite w s m e prf end.
  Definition index w m e := (e-emin w)*unit w + Z.pos m.
  Definition magnitude w (a:t w) :=
    match a with
    | @Binary.B754_zero _ _ _=>0
    | @Binary.B754_infinity _ _ _=>inf w
    | @Binary.B754_nan _ _ _ p _=>inf w+Z.pos p
    | @Binary.B754_finite _ _ _ m e _=>index w m e end.
  Definition mag w (a:t w):=Z.to_N (magnitude w a).
  Definition encode w s v:=(flag s * W.half w + v)%N.
  Lemma digits m :
    let d:=Z.pos (SpecFloat.digits2_pos m) in 2^(d-1)<=Z.pos m<2^d.
  Proof.
    intro d. unfold d. rewrite Digits.Zpos_digits2_pos.
    exact (Digits.Zdigits_correct Zaux.radix2 (Z.pos m)).
  Qed.
  Lemma bounded w m e :
    SpecFloat.bounded (prec w) (emax w) m e=true ->
    emin w<=e<=emax w-prec w /\ 0<Z.pos m<2*unit w /\
    (e=emin w \/ unit w<=Z.pos m).
  Proof.
    unfold SpecFloat.bounded,SpecFloat.canonical_mantissa,SpecFloat.fexp.
    rewrite andb_true_iff,Z.leb_le. intros [C X]. apply Zeq_bool_eq in C.
    change (SpecFloat.emin (prec w) (emax w)) with (emin w) in C.
    pose proof (digits m) as D. cbv zeta in D.
    assert (B:2^Z.pos (SpecFloat.digits2_pos m)<=2^prec w) by (apply Z.pow_le_mono_r;lia).
    assert (P:2^prec w=2*unit w) by (destruct w;reflexivity). rewrite P in B.
    split;[lia|]. split;[lia|].
    destruct (Z.eq_dec e (emin w));[now left|right].
    unfold unit. eapply Z.le_trans;[|exact (proj1 D)].
    apply Z.pow_le_mono_r;unfold prec in *;lia.
  Qed.
  Lemma payload w m :
    Binary.nan_pl (prec w) m=true -> 0<Z.pos m<unit w.
  Proof.
    unfold Binary.nan_pl,prec,unit. rewrite Z.ltb_lt. intro H.
    pose proof (digits m) as D. cbv zeta in D.
    split;[lia|]. eapply Z.lt_le_trans;[exact (proj2 D)|]. apply Z.pow_le_mono_r;lia.
  Qed.

  Lemma finite_range w m e :
    SpecFloat.bounded (prec w) (emax w) m e=true -> 0<index w m e<inf w.
  Proof.
    intro H. destruct (bounded _ _ _ H) as [A [B D]].
    unfold index. destruct w;cbv [inf special ew unit mw emin prec emax] in *;lia.
  Qed.
  Lemma range w a : 0<=magnitude w a<half w.
  Proof.
    destruct a as [s|s|s p P|s m e E];cbn [magnitude].
    - destruct w;split;compute;try reflexivity;discriminate.
    - destruct w;split;compute;try reflexivity;discriminate.
    - pose proof (payload _ _ P).
      destruct w;cbv [inf half special ew unit mw] in *;lia.
    - pose proof (finite_range _ _ _ E).
      assert (inf w<half w) by (destruct w;reflexivity). lia.
  Qed.
  Lemma half_width w : Z.of_N (W.half w)=half w.
  Proof. destruct w;reflexivity. Qed.
  Lemma small w a : (mag w a<W.half w)%N.
  Proof.
    apply N2Z.inj_lt. unfold mag. pose proof (range w a).
    rewrite Z2N.id,half_width;lia.
  Qed.
  Lemma magnitude_ok w a : Z.of_N (mag w a)=magnitude w a.
  Proof. apply Z2N.id,range. Qed.
  Definition repr w (a:t w):=Bits.bits_of_binary_float (mw w) (ew w) a.
  Lemma repr_ok w a : Z.of_N (raw w a)=repr w a.
  Proof.
    pose proof (Bits.bits_of_binary_float_range (mw w) (ew w) ltac:(destruct w;reflexivity)
      ltac:(destruct w;reflexivity) a) as B.
    destruct w.
    - change (Z.of_N (Z.to_N (Int64.unsigned (Int64.repr (repr true a))))=repr true a).
      rewrite Z2N.id by apply Int64.unsigned_range.
      apply Int64.unsigned_repr. change (0<=repr true a<18446744073709551616) in B.
      change (0<=repr true a<=18446744073709551615). lia.
    - change (Z.of_N (Z.to_N (Int.unsigned (Int.repr (repr false a))))=repr false a).
      rewrite Z2N.id by apply Int.unsigned_range.
      apply Int.unsigned_repr. change (0<=repr false a<4294967296) in B.
      change (0<=repr false a<=4294967295). lia.
  Qed.
  Lemma repr_formula w a :
    repr w a=(if sign w a then half w else 0)+magnitude w a.
  Proof.
    assert (M:0<=mw w) by (destruct w;compute;discriminate).
    unfold repr,Bits.bits_of_binary_float. destruct a as [s|s|s p P|s m e E];
      cbn [sign Binary.Bsign magnitude];cbv zeta.
    - unfold Bits.join_bits,half,unit. rewrite Z.shiftl_mul_pow2 by exact M. destruct s;ring.
    - unfold Bits.join_bits,half,inf,special,unit. rewrite Z.shiftl_mul_pow2 by exact M. destruct s;ring.
    - unfold Bits.join_bits,half,inf,special,unit. rewrite Z.shiftl_mul_pow2 by exact M. destruct s;ring.
    - destruct (bounded _ _ _ E) as [B [D K]].
      unfold Bits.join_bits,half,unit,index. change (SpecFloat.emin (mw w+1) (2^(ew w-1))) with (emin w). unfold unit.
      destruct (Zle_bool 0 (Z.pos m-2^mw w)) eqn:H;
        rewrite Z.shiftl_mul_pow2 by exact M.
      + destruct s;ring.
      + apply Z.leb_gt in H. unfold unit in K. assert (e=emin w) by lia. subst e.
        destruct s;ring.
  Qed.
  Lemma word w a : raw w a=encode w (sign w a) (mag w a).
  Proof.
    apply N2Z.inj. unfold encode. rewrite repr_ok,repr_formula,N2Z.inj_add,N2Z.inj_mul,
      half_width,magnitude_ok. destruct (sign w a);cbn [flag Z.of_N];ring.
  Qed.
  Lemma resign w s a : raw w (signed w s a)=encode w s (mag w a).
  Proof. rewrite word. destruct a;reflexivity. Qed.

  Local Open Scope N_scope.
  Lemma bound w a : raw w a<W.modulus w.
  Proof.
    rewrite word,W.twice. pose proof (small w a). unfold encode.
    destruct (sign w a);cbn [flag];lia.
  Qed.
  Lemma signbit w a : NumWords.sign w (raw w a)=flag (sign w a).
  Proof.
    rewrite W.sign by apply bound. unfold W.negative. rewrite word.
    pose proof (small w a). unfold encode.
    destruct (sign w a);f_equal;[apply N.leb_le|apply N.leb_gt];cbn [flag];lia.
  Qed.
  Lemma low w a : raw w a mod W.half w=mag w a.
  Proof.
    rewrite word. unfold encode. symmetry. apply N.mod_unique with (flag (sign w a));[apply small|ring].
  Qed.
  Lemma disjoint w a : N.land (mag w a) (W.half w)=0.
  Proof.
    unfold W.half. apply N.bits_inj. intro j. rewrite N.land_spec,N.pow2_bits_eqb,N.bits_0.
    destruct (N.eqb_spec (W.width w-1) j) as [E|];[|apply andb_false_r].
    subst j. rewrite andb_true_r. apply N.bits_above_log2.
    apply W.log_limit;[destruct w;reflexivity|apply small].
  Qed.
  Lemma sign_set w a : mag w a+W.half w=N.lor (mag w a) (W.half w).
  Proof.
    rewrite N.add_nocarry_lxor by apply disjoint. apply N.lxor_lor,disjoint.
  Qed.
  Definition mask w:=white 64-W.half w.
  Lemma unsigned w a : N.land (raw w a) (mask w)=mag w a.
  Proof.
    pose proof (small w a) as D. unfold W.half in D.
    assert (A:N.land (mag w a) (mask w)=mag w a).
    { assert (E:N.land (mag w a) (N.ones (W.width w-1))=mag w a)
        by (rewrite N.land_ones;apply N.mod_small;exact D).
      rewrite <-E at 1. rewrite <-N.land_assoc.
      assert (B:N.land (N.ones (W.width w-1)) (mask w)=N.ones (W.width w-1))
        by (destruct w;reflexivity).
      now rewrite B. }
    rewrite word. unfold encode. destruct (sign w a).
    - change (flag true) with 1. rewrite N.mul_1_l,N.add_comm,sign_set,N.land_lor_distr_l,A.
      assert (B:N.land (W.half w) (mask w)=0) by (destruct w;reflexivity).
      now rewrite B,N.lor_0_r.
    - exact A.
  Qed.
  Lemma high w a : N.land (raw w a) (W.half w)=flag (sign w a)*W.half w.
  Proof.
    rewrite word. unfold encode. destruct (sign w a);[|exact (disjoint w a)].
    change (flag true) with 1. rewrite N.mul_1_l,N.add_comm,sign_set,N.land_lor_distr_l.
    now rewrite disjoint,N.land_diag,N.lor_0_l.
  Qed.
  Lemma toggle w a :
    N.lxor (raw w a) (W.half w)=raw w (signed w (negb (sign w a)) a).
  Proof.
    rewrite resign,word. unfold encode. destruct (sign w a);cbn [negb flag].
    - rewrite N.mul_1_l,N.mul_0_l,N.add_0_l,N.add_comm,N.add_nocarry_lxor by apply disjoint.
      now rewrite N.lxor_assoc,N.lxor_nilpotent,N.lxor_0_r.
    - rewrite N.mul_1_l,N.mul_0_l,N.add_0_l,N.add_comm,N.add_nocarry_lxor by apply disjoint. reflexivity.
  Qed.
  Lemma copy w a b :
    N.lor (N.land (raw w a) (mask w)) (N.land (raw w b) (W.half w))=
    raw w (signed w (sign w b) a).
  Proof.
    rewrite resign,unsigned,high. unfold encode. destruct (sign w b);cbn [flag].
    - now rewrite N.mul_1_l,N.add_comm,sign_set.
    - apply N.lor_0_r.
  Qed.
End FloatWord.
