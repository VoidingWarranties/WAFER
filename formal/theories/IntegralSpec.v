(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export IntegralReal.
Import FloatIssue IntegralReal.
Module IntegralSpec.
  Module V:=PackReal.
  Module B:=FloatFields.
  Module F1:=Wasm_float.Float64.
  Local Open Scope R_scope.
  Definition threshold (w b h:bool) : W.t w:=
    let m:=SpecFloat.cond_Zopp b 1 in
    match w as u return W.t u with
    |true=>if h then F1.normalise m (-1) else F1.BofZ m
    |false=>if h then F0.normalise m (-1) else F0.BofZ m
    end.
  Definition test (b h:bool) first second:=
    cmp_of_comparison (if b then Clt else Cgt) first &&
    cmp_of_comparison (if b then if h then Cge else Cgt else Clt) second.
  Definition check w (a:W.t w) b h:=
    test b h (Bcompare _ _ a (W.zero w b)) (Bcompare _ _ a (threshold w b h)).
  Definition action {A:Type} d (f:bool->bool->bool) (z:bool->A) (other:A) :=
    match d with
    |ceil_=>if f true false then z true else other
    |floor_=>if f false false then z false else other
    |trunc_=>if f false false then z false else if f true false then z true else other
    |nearest_=>if f false true then z false else if f true true then z true else other
    end.
  Definition convert w d a:=match count w d a with
    |Some z=>R0.ofZ w z |None=>a end.
  Definition body w d a:=action d (check w a) (W.zero w) (convert w d a).
  Definition output w d a:=if W.nan w a then W.qnan w else
    if B.infinity w a then a else if B.zero w a then a else body w d a.
  Lemma semantic w d a :
    app_unop (kind d) (W.val w a)=W.val w (output w d a).
  Proof.
    destruct w,d;destruct a as [s|s|s p H|s m e P];try reflexivity;
      destruct s;reflexivity.
  Qed.
  Lemma constants w b h :
    V.finite w (threshold w b h)=true /\
    V.num w (threshold w b h)=R0.signed b (if h then /2 else 1).
  Proof.
    destruct w,b,h;split;try reflexivity.
    - change (IZR (-4503599627370496)*/IZR 9007199254740992=-(/2)). field.
    - change (IZR (-4503599627370496)*/IZR 4503599627370496=-1). field.
    - change (IZR (4503599627370496)*/IZR 9007199254740992=(/2)). field.
    - change (IZR (4503599627370496)*/IZR 4503599627370496=1). field.
    - change (IZR (-8388608)*/IZR 16777216=-(/2)). field.
    - change (IZR (-8388608)*/IZR 8388608=-1). field.
    - change (IZR (8388608)*/IZR 16777216=(/2)). field.
    - change (IZR (8388608)*/IZR 8388608=1). field.
  Qed.

  Definition tiny (b h:bool) x :=
    if h then if b then x<=/2 else x</2 else x<1.
  Lemma guard_real s x b h : 0<x ->
    (test b h (Some (Rcompare (R0.signed s x) 0))
      (Some (Rcompare (R0.signed s x) (R0.signed b (if h then /2 else 1))))=true
      <-> s=b /\ tiny b h x).
  Proof.
    intro L. unfold test,tiny. destruct s,b,h;unfold R0.signed;
      repeat match goal with |-context [Rcompare ?u ?v]=>destruct (Rcompare_spec u v) end;
      cbn [cmp_of_comparison andb];intuition (try discriminate;lra).
  Qed.
  Lemma checked w a b h : R0.nonzero w a ->
    (check w a b h=true <-> W.sign w a=b /\ tiny b h (R0.mag w a)).
  Proof.
    intros H. unfold check.
    destruct (constants w b h) as [F0 X].
    rewrite (Bcompare_correct _ _ _ (W.zero w b) (proj1 H) eq_refl),
      (Bcompare_correct _ _ _ _ (proj1 H) F0).
    unfold V.num in X. pose proof (R0.original w a (proj1 H)) as U.
    unfold V.num in U. rewrite X,U. apply guard_real. exact (R0.positive _ _ H).
  Qed.
  Definition fire d w a :=
    let b:=W.sign w a in
    match d with
    |ceil_=>b && check w a true false
    |floor_=>negb b && check w a false false
    |trunc_=>check w a b false
    |nearest_=>check w a b true
    end.
  Lemma same w d a : R0.nonzero w a ->
    body w d a=if fire d w a then W.zero w (W.sign w a) else convert w d a.
  Proof.
    intro H. assert (D:forall b h, W.sign w a<>b -> check w a b h=false).
    { intros b h L. destruct (check w a b h) eqn:U;try reflexivity.
      apply (checked _ _ _ _ H) in U. tauto. }
    unfold body,action,fire. destruct (W.sign w a) eqn:S0;[specialize (D false)|specialize (D true)];
      destruct d;repeat rewrite D by congruence;reflexivity.
  Qed.
  Lemma condition w d a : R0.nonzero w a ->
    (fire d w a=true -> magnitude w d a=0%Z) /\
    (magnitude w d a=0%Z -> W.sign w a=true -> fire d w a=true).
  Proof.
    intro H. unfold magnitude,fire.
    rewrite (proj2 (amounts (direction d (W.sign w a)) _ (R0.positive _ _ H))).
    destruct (W.sign w a) eqn:S0,d;cbn [direction small andb negb];
      rewrite ?(checked _ _ _ _ H);unfold tiny;intuition (try discriminate;lra).
  Qed.

  Lemma signed w b z : (0<=z)%Z -> (z=0%Z -> b=false) ->
    V.result w b (IZR z) (R0.ofZ w (SpecFloat.cond_Zopp b z)).
  Proof.
    intros P Q0. pose proof (R0.integer w (SpecFloat.cond_Zopp b z)) as H.
    destruct b;cbn [SpecFloat.cond_Zopp] in *.
    - assert (z<>0%Z) by (intro E;discriminate (Q0 E)).
      rewrite opp_IZR,Rabs_Ropp,Rabs_pos_eq,(proj2 (Z.ltb_lt (-z) 0) ltac:(lia)) in H
        by (apply IZR_le;lia). exact H.
    - rewrite Rabs_pos_eq,(proj2 (Z.ltb_ge z 0) ltac:(lia)) in H by (apply IZR_le;lia).
      exact H.
  Qed.
  Lemma zero w b : V.result w b 0 (W.zero w b).
  Proof.
    unfold V.result,V.gives,Nearest.quantize. rewrite round_0 by typeclasses eauto.
    rewrite Rlt_bool_true by apply bpow_gt_0. split;[exact Rabs_R0|split;reflexivity].
  Qed.
  Lemma rounded w d a : R0.nonzero w a ->
    V.result w (W.sign w a) (IZR (magnitude w d a)) (output w d a).
  Proof.
    intro H. assert (D:output w d a=body w d a)
      by (destruct a;destruct H as [H D];try discriminate;reflexivity).
    rewrite D,(same _ _ _ H).
    destruct (condition _ d _ H) as [U X]. destruct (fire d w a) eqn:A.
    - rewrite (U eq_refl). apply zero.
    - unfold convert. assert (E0:count w d a=Some (SpecFloat.cond_Zopp (W.sign w a) (magnitude w d a)))
        by (destruct a;destruct H as [G H];try discriminate;apply IntegralReal.integer).
      rewrite E0. apply signed.
      + exact (proj1 (amounts _ _ (R0.positive _ _ H))).
      + intros M. destruct (W.sign w a);[specialize (X M eq_refl);discriminate|reflexivity].
  Qed.
  Lemma bypass w a y : R0.nonzero w a ->
    V.result w (W.sign w a) (R0.mag w a) y -> a=y.
  Proof.
    intro H. unfold R0.mag. rewrite (R0.initial _ _ (proj1 H)).
    unfold V.result,V.gives,Nearest.quantize.
    rewrite round_NE_abs by apply R0.valid. rewrite round_generic by
      (try typeclasses eauto;apply generic_format_B2R).
    rewrite Rlt_bool_true by apply abs_B2R_lt_emax.
    intros [X [D L]]. apply B2R_Bsign_inj;[exact (proj1 H)|exact D| |symmetry;exact L].
    change (V.num w a=V.num w y). rewrite (R0.original w a (proj1 H)),(R0.original w y D),L.
    unfold R0.mag. now rewrite (R0.initial _ _ (proj1 H)),(R0.initial _ _ D),X.
  Qed.
  Lemma large w b m e p d :
    (0<=e)%Z ->
    output w d (W.finite w b m e p)=W.finite w b m e p.
  Proof.
    intro E0. symmetry. assert (H:R0.nonzero w (W.finite w b m e p)) by (split;reflexivity).
    apply bypass;[exact H|]. rewrite (is_whole w b m e p d E0). apply rounded,H.
  Qed.
End IntegralSpec.
