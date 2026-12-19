(* SPDX-License-Identifier: Apache-2.0 *)
(* The integer part of m * 2^e. The datapath sees the same magnitude
   with its radix point shifted to bit 62. *)
From Sable Require Export FloatSeed.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module Truncate.
  Local Open Scope Z_scope.
  Module S:=FloatSeed.
  Module B:=FloatFields.
  Definition whole m e := if e <? 0 then m/2^(-e) else m*2^e.
  Definition amount a k := whole (Z.of_N a) (k-62).
  Lemma scale m e j : 0<=j -> whole (m*2^j) (e-j)=whole m e.
  Proof.
    intro J. unfold whole.
    destruct (Z.ltb_spec (e-j) 0),(Z.ltb_spec e 0).
    - replace (-(e-j)) with ((-e)+j) by lia. rewrite Z.pow_add_r by lia.
      apply Z.div_mul_cancel_r;apply Z.pow_nonzero;lia.
    - replace j with (e+(-(e-j))) at 1 by lia. rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc,Z.div_mul;[reflexivity|apply Z.pow_nonzero;lia].
    - lia.
    - rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia. f_equal;f_equal;lia.
  Qed.
  Lemma finite w s m e prf :
    let a:=W.finite w s m e prf in amount (S.mant w a) (S.power w a)=whole (Z.pos m) e.
  Proof.
    intro a. unfold a,amount.
    destruct (S.finite w s m e prf) as [X Y0]. rewrite X,Y0,N2Z.inj_mul.
    assert (K:Z.of_N (S.gain w)=2^(62-W.mw w)) by (destruct w;reflexivity).
    rewrite K. replace (e+W.mw w-62) with (e-(62-W.mw w)) by lia.
    apply scale. destruct w;compute;discriminate.
  Qed.
  Lemma positive a k : 0<=amount a k.
  Proof.
    unfold amount,whole. destruct (Z.ltb_spec (k-62) 0);
      [apply Z.div_pos|apply Z.mul_nonneg_nonneg];[lia| |lia| ].
    - apply Z.pow_pos_nonneg;lia.
    - apply Z.pow_nonneg;lia.
  Qed.
  Lemma small a k : (a<2^63)%N -> k<0 -> amount a k=0.
  Proof.
    intros A K. unfold amount,whole. rewrite (proj2 (Z.ltb_lt (k-62) 0) ltac:(lia)).
    apply Z.div_small. split;[lia|]. eapply Z.lt_le_trans with (2^63).
    - lia.
    - apply Z.pow_le_mono_r;lia.
  Qed.
  Lemma large a k : (2^62<=a)%N -> 63<k -> 2^64<=amount a k.
  Proof.
    intros A K. unfold amount,whole. rewrite (proj2 (Z.ltb_ge (k-62) 0) ltac:(lia)).
    assert (H:2^2<=2^(k-62)) by (apply Z.pow_le_mono_r;lia).
    change (2^62*2^2<=Z.of_N a*2^(k-62)). apply Z.mul_le_mono_nonneg;lia.
  Qed.
  Lemma shift a k : k<62 -> amount (a/2)%N (k+1)=amount a k.
  Proof.
    intro K. unfold amount,whole. rewrite N2Z.inj_div. change (Z.of_N 2) with 2.
    destruct (Z.ltb_spec (k-62) 0);[|lia].
    replace (-(k-62)) with (1+(-(k+1-62))) by lia. rewrite Z.pow_add_r by lia.
    rewrite <-Z.div_div by (try apply Z.pow_pos_nonneg;lia).
    destruct (Z.ltb_spec (k+1-62) 0);[reflexivity|].
    replace (k+1-62) with 0 by lia. now rewrite Z.div_1_r,Z.mul_1_r.
  Qed.

  Definition signed s v := SpecFloat.cond_Zopp s v.
  Definition integer w a:=signed (W.sign w a) (amount (S.mant w a) (S.power w a)).
  Lemma bridge w a :
    IEEE754_extra.ZofB _ _ a = if B.special w a then None else Some (integer w a).
  Proof.
    destruct a as [s|s|s p H|s m e H];try reflexivity;unfold integer.
    - destruct (S.zero w s) as [X Y0]. unfold W.zero in X,Y0. rewrite X,Y0.
      rewrite small by (destruct w;reflexivity). destruct s;reflexivity.
    - pose proof (finite w s m e H) as Q. unfold W.finite in Q. rewrite Q. destruct e as [|e|e],s;try reflexivity.
      all:unfold B.special,W.nan,B.infinity,whole;cbn [IEEE754_extra.ZofB Binary.is_nan orb Z.ltb];
        unfold signed,SpecFloat.cond_Zopp;cbn [W.sign Binary.Bsign];
        first [reflexivity|f_equal;apply Z.mul_opp_l|f_equal;now rewrite Z.mul_1_r].
  Qed.
  Lemma overflow w a : B.special w a=false -> 63<S.power w a ->
    2^64<=amount (S.mant w a) (S.power w a).
  Proof.
    intros A H. apply large;[|exact H]. destruct a as [s|s|s p D|s m e D];try discriminate.
    - destruct w;discriminate.
    - apply S.normal. unfold W.finite;lia.
  Qed.
  Lemma last a k : (a<2^63)%N -> 62<=k<=63 ->
    let z:=if k =? 63 then (a*2)%N else a in
    Z.of_N z=amount a k /\ (z<2^64)%N.
  Proof.
    intros A H z. assert (D:k=62 \/ k=63) by lia. unfold z,amount,whole.
    destruct D as [->| ->].
    - split;[symmetry;apply Z.mul_1_r|change (a<2^64)%N;lia].
    - split;[apply N2Z.inj_mul|change (a*2<2^64)%N;lia].
  Qed.
End Truncate.
