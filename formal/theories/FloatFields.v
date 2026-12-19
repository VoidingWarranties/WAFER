(* SPDX-License-Identifier: Apache-2.0 *)
(* Split sign, biased exponent, and fraction. The encoded exponent
   of the smallest normal and the subnormals has one effective value. *)
From Sable Require Export FloatSign.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module FloatFields.
  Local Open Scope Z_scope.
  Definition tiny w m := (Z.pos m <? W.unit w).
  Definition exp w (a:W.t w) :=
    match a with
    | @Binary.B754_zero _ _ _=>0
    | @Binary.B754_finite _ _ _ m e _=>if tiny w m then 0 else e-W.emin w+1
    | _=>W.special w end.
  Definition frac w (a:W.t w) :=
    match a with
    | @Binary.B754_nan _ _ _ p _=>Z.pos p
    | @Binary.B754_finite _ _ _ m _ _=>if tiny w m then Z.pos m else Z.pos m-W.unit w
    | _=>0 end.
  Definition zero w (a:W.t w):=match a with @Binary.B754_zero _ _ _=>true|_=>false end.
  Definition infinity w (a:W.t w):=match a with @Binary.B754_infinity _ _ _=>true|_=>false end.
  Definition special w a:=W.nan w a || infinity w a.
  Lemma size w : 0<W.special w /\ 0<W.unit w /\ W.emax w-W.prec w-W.emin w+1<W.special w.
  Proof. destruct w;repeat split;reflexivity. Qed.
  Lemma range w a :
    0<=exp w a<=W.special w /\ 0<=frac w a<W.unit w /\
    W.magnitude w a=W.unit w *exp w a+frac w a.
  Proof.
    destruct (size w) as [P [Q K]].
    destruct a as [s|s|s p H|s m e H];cbn [exp frac W.magnitude];unfold W.inf,W.index.
    - repeat split;try lia;ring.
    - repeat split;try lia;ring.
    - pose proof (W.payload _ _ H). repeat split;try lia;ring.
    - destruct (W.bounded _ _ _ H) as [E [A D]]. unfold tiny.
      destruct (Z.ltb_spec (Z.pos m) (W.unit w));repeat split;try lia;nia.
  Qed.
  Lemma special_exp w a : (exp w a =? W.special w)=special w a.
  Proof.
    destruct (size w) as [P [Q K]].
    destruct a as [s|s|s p H|s m e H];cbn [exp].
    - apply Z.eqb_neq;lia.
    - apply Z.eqb_refl.
    - apply Z.eqb_refl.
    - pose proof (W.bounded _ _ _ H). destruct (tiny w m);apply Z.eqb_neq;lia.
  Qed.
  Lemma nan w a : special w a && negb (frac w a =? 0)=W.nan w a.
  Proof. destruct a;reflexivity. Qed.
  Lemma no_bits w a : (W.mag w a =? 0)%N=zero w a.
  Proof.
    pose proof (W.magnitude_ok w a) as G. pose proof (size w) as D0.
    destruct a as [s|s|s p H|s m e H];[reflexivity| | |];apply N.eqb_neq;
      cbn [W.magnitude] in G;unfold W.inf in G.
    - nia.
    - nia.
    - pose proof (W.finite_range _ _ _ H). lia.
  Qed.
  Local Open Scope N_scope.
  Definition unit w:=Z.to_N (W.unit w).
  Definition cap w:=Z.to_N (W.special w)+1.
  Definition shift (w:bool):=if w then 1 else 2^29.
  Lemma parts w a :
    W.raw w a / unit w mod cap w=Z.to_N (exp w a) /\
    W.raw w a mod unit w=Z.to_N (frac w a).
  Proof.
    destruct (range w a) as [X [Y0 H]]. pose proof (size w) as D0.
    assert (A:Z.to_N (frac w a)<unit w) by (unfold unit;lia).
    assert (B:Z.to_N (exp w a)<cap w) by (unfold cap;lia).
    assert (K:WasmWord.half w=unit w*cap w) by (destruct w;reflexivity).
    assert (E:W.raw w a=unit w*(cap w*flag (W.sign w a)+Z.to_N (exp w a))+Z.to_N (frac w a)).
    { rewrite W.word. unfold W.encode,W.mag. rewrite H,K,Z2N.inj_add,Z2N.inj_mul by nia.
      unfold unit;ring. }
    split.
    - rewrite <-(N.div_unique _ _ _ _ A E).
      symmetry. apply N.mod_unique with (flag (W.sign w a));[exact B|reflexivity].
    - exact (eq_sym (N.mod_unique _ _ _ _ A E)).
  Qed.

  Definition has (s:file) w (x:signal 64) a :=
    src (s Op)=w /\ compute x s pins=W.raw w a.
  Lemma mag s w x a :
    has s w x a -> compute (F.mag x) s pins=W.mag w a.
  Proof.
    intros [D E].
    change ((if src (s Op) then field 0 63 (compute x s pins)
      else field 0 31 (compute x s pins))=W.mag w a).
    rewrite D,E,!NumWords.low. destruct w;apply W.low.
  Qed.
  Lemma sign s w x a :
    has s w x a -> compute (Logic.signbit F.src64 x) s pins=flag (W.sign w a).
  Proof.
    intros [D E]. rewrite NumWords.signbit.
    change (truth (compute F.src64 s pins)) with (src (s Op)).
    rewrite D,E. apply W.signbit.
  Qed.
  Lemma exponent s w x a :
    has s w x a -> compute (F.exponent x) s pins=Z.to_N (exp w a).
  Proof.
    intros [D E].
    change ((if src (s Op) then field 52 11 (compute x s pins)
      else field 23 8 (compute x s pins))=Z.to_N (exp w a)).
    rewrite D,E. destruct w;exact (proj1 (parts _ _)).
  Qed.
  Lemma fraction s w x a :
    has s w x a -> compute (F.frac x) s pins=Z.to_N (frac w a)*shift w.
  Proof.
    intros [D E].
    change ((if src (s Op) then field 0 52 (compute x s pins)
      else field 0 23 (compute x s pins)*2^29+0)=Z.to_N (frac w a)*shift w).
    rewrite D,E,!NumWords.low,N.add_0_r,<-(proj2 (parts _ _)).
    destruct w;[cbn [shift];now rewrite N.mul_1_r|reflexivity].
  Qed.
  Lemma exceptional s w x a :
    has s w x a -> compute (F.special (F.exponent x)) s pins=flag (special w a).
  Proof.
    intro D.
    change (flag (compute (F.exponent x) s pins =?
      (if src (s Op) then 2047 else 255))=flag (special w a)).
    rewrite (proj1 D),(exponent _ _ _ _ D),<-special_exp.
    replace (if w then 2047 else 255) with (Z.to_N (W.special w)) by (destruct w;reflexivity).
    pose proof (range w a). pose proof (size w).
    destruct (N.eqb_spec (Z.to_N (exp w a)) (Z.to_N (W.special w))),
      (Z.eqb_spec (exp w a) (W.special w));try reflexivity;lia.
  Qed.
  Lemma isnan s w x a :
    has s w x a ->
    compute (band (F.special (F.exponent x)) (Logic.nonzero (F.frac x))) s pins=flag (W.nan w a).
  Proof.
    intro D. change (N.land (compute (F.special (F.exponent x)) s pins)
      (flag (negb (compute (F.frac x) s pins =? 0)))=flag (W.nan w a)).
    rewrite (exceptional _ _ _ _ D),(fraction _ _ _ _ D),Addresses.and_flag,<-nan.
    assert (L:0<shift w) by (destruct w;reflexivity).
    pose proof (range w a).
    destruct (N.eqb_spec (Z.to_N (frac w a)*shift w) 0),(Z.eqb_spec (frac w a) 0);
      try reflexivity;nia.
  Qed.
  Lemma iszero s w x a :
    has s w x a -> compute (Logic.is (F.mag x) 0) s pins=flag (zero w a).
  Proof.
    intro D. change (flag (compute (F.mag x) s pins =? 0)=flag (zero w a)).
    now rewrite (mag _ _ _ _ D),no_bits.
  Qed.
End FloatFields.
