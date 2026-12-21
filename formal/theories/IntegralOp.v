(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export IntegralClock IntegralSpec.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module IntegralOp.
  Module R0:=FloatReal.
  Module I:=IntegralReal.
  Module M:=IntegralSpec.
  Module B:=FloatFields.
  Module S:=FloatSeed.
  Module X:=FloatSpecial.
  Module D:=FloatStart.
  Module E:=Exponent.
  Module T:=Sticky.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition op w d:=FloatSign.opcode w (I.code d).
  Lemma controls w d :
    let k:=op w d in floating k=true /\ dst k=w /\ src k=w /\
    to_int k=false /\ from_int k=false /\ S.mul_sign k=false /\
    choice k=F.rounded /\ D.route k=Integral /\ FloatIssue.fn k=I.code d.
  Proof. destruct w,d;repeat split;reflexivity. Qed.
  Definition fixed := Mirror.cmp true cGe (minus (Logic.pad 2 F.ex) F.bias)
    (mux F.src64 (lit 13 52) (lit 13 23)).
  Definition whole w a:=negb (S.power w a <? W.mw w)%Z.
  Lemma test s w a :
    B.has s w Logic.x a -> compute fixed s pins=flag (whole w a).
  Proof.
    intro H. change (flag (negb (Words.signed 13
      (clip 13 (modulus 13+compute (F.exponent Logic.x) s pins-
        (if src (s Op) then 1023 else 127))) <?
       Words.signed 13 (if src (s Op) then 52 else 23))%Z)=flag (whole w a)).
    rewrite (proj1 H),(B.exponent _ _ _ _ H).
    replace (if w then 1023 else 127) with (E.enc (W.bias w)) by (destruct w;reflexivity).
    replace (if w then 52 else 23) with (E.enc (W.mw w)) by (destruct w;reflexivity).
    pose proof (proj1 (B.range w a)) as K.
    assert (0<=B.exp w a<=2047)%Z by (destruct w;cbv [W.special W.ew] in *;lia).
    rewrite <-(E.nonnegative (B.exp w a) ltac:(lia)),E.sub,!E.signed
       by (pose proof (PackClock.size w);pose proof (Nearest.lengths w);unfold E.valid;lia).
    assert (127<=W.bias w)%Z by (destruct w;compute;discriminate).
    unfold whole,S.power. pose proof (PackClock.size w). pose proof (Nearest.lengths w).
    destruct (Z.ltb_spec (B.exp w a-W.bias w) (W.mw w)),
      (Z.ltb_spec (Z.max 1 (B.exp w a)-W.bias w) (W.mw w));try reflexivity;lia.
  Qed.
  Definition fast w a:=B.special w a || B.zero w a || whole w a.
  Lemma decision s w a d :
    B.has s w Logic.x a -> dst (s Op)=w ->
    value s F.rounded=(fast w a,if fast w a then W.raw w (M.output w d a)
                                 else compute F.qnan s pins).
  Proof.
    intros H V.
    assert (J:compute (bor (F.special F.ex) F.zx) s pins=flag (B.special w a || B.zero w a)).
    { change (N.lor (compute (F.special F.ex) s pins) (compute F.zx s pins)=
        flag (B.special w a || B.zero w a)).
      rewrite (X.ex _ _ _ H),(X.zx _ _ _ H),Addresses.or_flag. reflexivity. }
    unfold F.rounded,F.first. cbn [List.fold_right fst snd].
    rewrite (X.branch _ _ _ _ _ (X.nx _ _ _ H)),(X.branch _ _ _ _ _ J),(X.branch _ _ _ _ _ (test _ _ _ H)).
    assert (Y0:value s (F.fast_value F.raw_x)=(true,W.raw w a))
      by exact (f_equal (pair true) (FloatSign.x s w a (proj1 H) (proj2 H))).
    assert (Z:value s (F.fast_value F.qnan)=(true,W.raw w (W.qnan w)))
      by exact (f_equal (pair true) (X.qnan _ _ V)).
    rewrite Y0,Z. unfold fast.
    destruct a as [b|b|b p P0|b m e P0];try reflexivity.
    change (B.special w (B754_finite _ _ b m e P0)) with false.
    change (B.zero w (B754_finite _ _ b m e P0)) with false.
    change (W.nan w (B754_finite _ _ b m e P0)) with false.
    change (B754_finite _ _ b m e P0) with (W.finite w b m e P0).
    unfold whole. rewrite (proj2 (S.finite _ _ _ _ _)).
    destruct (Z.ltb_spec (e+W.mw w) (W.mw w));[reflexivity|].
    rewrite M.large by lia. reflexivity.
  Qed.

  Lemma calculate w d a :
    verifies (op w d) (one (W.val w a)) 193 (ok (W.val w (M.output w d a))).
  Proof.
    intros s G O A0 Y0. destruct (controls w d) as [P0 [T0 [I0 [U0 [Q [H [C0 [Z J0]]]]]]]].
    rewrite <-O in P0,T0,I0,U0,Q,H,C0,Z,J0.
    assert (J:B.has s w Logic.x a) by exact (conj I0 A0).
    pose proof (decision _ _ _ d J T0) as E0.
    destruct (fast w a) eqn:L.
    - eapply NumericPath.relax;[exact (D.bypass _ _ _ _ G eq_refl P0 U0 C0 E0)|lia].
    - assert (V0:D.invalid s=false) by (unfold D.invalid;now rewrite U0).
      destruct (D.slow _ _ _ (conj G P0) C0 E0 V0) as [K J1]. rewrite Z in K.
      destruct (S.unary _ _ _ _ J1 J Q H) as [W0 M0 E1 F0 _].
      assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
      unfold fast,whole in L. rewrite !orb_false_iff,negb_false_iff,Z.ltb_lt in L.
      assert (H0:R0.nonzero w a) by (unfold R0.nonzero;rewrite R0.finite;destruct L as [[-> L] H0];tauto).
      apply (NumericPath.extend _ 1 _ 192 _ _ (tick (or_introl G))).
      refine (IntegralClock.loop 62 _ w d (W.sign w a) (S.mant w a) (S.power w a)
        (R0.mag w a) _ _ _ _ _ _ (T.exact _ _ _) (R0.positive _ _ H0) (M.rounded _ d _ H0)).
      + constructor;try assumption;now rewrite OP.
      + now rewrite OP.
      + apply S.bounds.
      + exact (proj1 (S.bounds w a)).
      + pose proof (S.bounds w a). assert (W.mw w<=52)%Z by (destruct w;compute;discriminate). lia.
  Qed.
  Theorem rounding w d a :
    refines (op w d) (one (W.val w a)) (BI_unop (W.ty w) (I.kind d)) 193
      (ok (W.val w (M.output w d a))).
  Proof.
    apply lift;[destruct w,d;reflexivity|destruct w,d;reflexivity|
      rewrite <-M.semantic;apply rs_unop|apply calculate].
  Qed.
End IntegralOp.
