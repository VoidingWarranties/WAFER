(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export AlignBits.
Import FloatIssue Words.
Module AddMagnitude.
  Module S:=FloatSeed.
  Module R0:=FloatReal.
  Module T:=Sticky.
  Module V:=PackReal.
  Module O:=FloatOrder.
  Module B:=FloatFields.
  Local Open Scope N_scope.
  Definition sign (sub b:bool):=if sub then negb b else b.
  Definition different b c:=xorb b c.
  Definition minus w sub a b:=different (W.sign w a) (sign sub (W.sign w b)).
  Definition swap w a b:=O.smaller w a b.
  Definition cancel w sub a b:=(W.mag w a =? W.mag w b) && minus w sub a b.
  Definition equal (w:bool) : W.t w->W.t w->bool :=
    match w as u return W.t u->W.t u->bool with
    |true=>@eqtype.eq_op Wasm_float.Float64.eqType
    |false=>@eqtype.eq_op Wasm_float.Float32.eqType end.
  Lemma equal_iff w a b : equal w a b=true <-> a=b.
  Proof.
    destruct w;unfold equal.
    - destruct (@eqtype.eqP Wasm_float.Float64.eqType a b);intuition congruence.
    - destruct (@eqtype.eqP Wasm_float.Float32.eqType a b);intuition congruence.
  Qed.
  Lemma abs w a :
    R0.nonzero w a ->
    V.finite w (W.signed w false a)=true /\ W.mag w (W.signed w false a)=W.mag w a /\
    V.num w (W.signed w false a)=R0.mag w a.
  Proof.
    intro G. unfold R0.mag. rewrite R0.initial by exact (proj1 G).
    destruct a as [b|b|b p P|b m e H];destruct G;try discriminate.
    split;[reflexivity|]. split;[reflexivity|].
    exact (eq_sym (R0.abs w b m e H)).
  Qed.
  Lemma compare w a b :
    R0.nonzero w a -> R0.nonzero w b ->
    Rcompare (R0.mag w a) (R0.mag w b)=(W.mag w a ?= W.mag w b).
  Proof.
    intros X Y0. destruct (abs _ _ X) as [D [M V0]].
    destruct (abs _ _ Y0) as [E0 [Q T0]].
    pose proof (O.bits w (W.signed w false a) (W.signed w false b)) as J.
    unfold O.cmp in J. rewrite (Bcompare_correct _ _ _ _ D E0),M,Q in J.
    rewrite <-V0,<-T0. unfold V.num.
    destruct a as [s|s|s p P|s m e H],b as [t|t|t q U|t n f K];destruct X,Y0;try discriminate.
    change (Some (Rcompare (V.num w (W.signed w false (W.finite w s m e H)))
                             (V.num w (W.signed w false (W.finite w t n f K))))=
      Some (W.mag w (W.finite w s m e H) ?= W.mag w (W.finite w t n f K))) in J.
    now injection J.
  Qed.
  Lemma same w a b :
    R0.nonzero w a -> R0.nonzero w b -> W.sign w a=W.sign w b ->
    W.mag w a=W.mag w b -> a=b.
  Proof.
    intros X Y0 S0 M. pose proof (compare _ _ _ X Y0) as J. rewrite M,N.compare_refl in J.
    apply Rcompare_Eq_inv in J. apply B2R_Bsign_inj;
      [exact (proj1 X)|exact (proj1 Y0)| |exact S0].
    change (V.num w a=V.num w b).
    now rewrite (R0.original w a (proj1 X)),(R0.original w b (proj1 Y0)),S0,J.
  Qed.
  Lemma cancellation w sub s m e p t n f q :
    let a:=W.finite w s m e p in let b:=W.finite w t n f q in
    equal w a (W.finite w (negb (sign sub t)) n f q)=cancel w sub a b.
  Proof.
    intros a b. apply Bool.eq_true_iff_eq. rewrite equal_iff.
    unfold cancel,minus. rewrite andb_true_iff,N.eqb_eq. split.
    - intro D. rewrite D. split;[unfold b;reflexivity|].
      unfold b. change (different (negb (sign sub t)) (sign sub t)=true).
      destruct (sign sub t);reflexivity.
    - intros [M H]. apply same;[split;reflexivity|split;reflexivity| |exact M].
      change (different s (sign sub t)=true) in H.
      change (s=negb (sign sub t)). destruct s,(sign sub t);try discriminate;reflexivity.
  Qed.

  Lemma order w a b :
    R0.nonzero w a -> R0.nonzero w b -> W.mag w b<=W.mag w a ->
    (S.power w b<=S.power w a)%Z /\
    (S.power w a=S.power w b -> S.mant w b<=S.mant w a) /\
    ((S.power w b<S.power w a)%Z -> 2^62<=S.mant w a).
  Proof.
    intros [V0 A0] [W0 B0] H. rewrite N2Z.inj_le,!W.magnitude_ok in H.
    destruct a as [s|s|s p P|s m e J],b as [t|t|t q U|t n f K];try discriminate.
    change (B754_finite _ _ s m e J) with (W.finite w s m e J).
    change (B754_finite _ _ t n f K) with (W.finite w t n f K).
    change (W.index w n f<=W.index w m e)%Z in H.
    destruct (S.finite w s _ _ J) as [M Y0]. destruct (S.finite w t _ _ K) as [X T0].
    rewrite M,Y0,X,T0.
    assert (D:(f<=e)%Z).
    { destruct (Z_lt_ge_dec e f);[pose proof (O.strict _ _ _ _ _ J K ltac:(lia))|];lia. }
    split;[lia|]. split.
    - intro E0. apply N.mul_le_mono_r. unfold W.index in H. replace f with e in H by lia. lia.
    - intro L. pose proof (W.bounded _ _ _ J). pose proof (W.bounded _ _ _ K).
      assert (W.unit w<=Z.pos m)%Z by lia.
      rewrite <-(proj1 (proj2 (proj2 (proj2 (RoundBits.sizes w))))).
      apply N.mul_le_mono_r. apply N2Z.inj_le. rewrite PackClock.unit. assumption.
  Qed.
  Lemma strict w a b (sub:bool) :
    R0.nonzero w a -> R0.nonzero w b -> W.mag w b<=W.mag w a ->
    (W.mag w a =? W.mag w b) && sub=false ->
    (0<AlignBits.eval sub (R0.mag w a) (R0.mag w b))%R.
  Proof.
    intros X Y0 K L. destruct sub;unfold AlignBits.eval.
    - rewrite andb_true_r,N.eqb_neq in L.
      assert (D:(R0.mag w b<R0.mag w a)%R).
      { apply Rcompare_Gt_inv. rewrite compare by assumption. rewrite N.compare_gt_iff. lia. }
      lra.
    - pose proof (R0.positive _ _ X). pose proof (R0.positive _ _ Y0). lra.
  Qed.
End AddMagnitude.
