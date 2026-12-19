(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export Normalize.
Import FloatIssue.
Module FloatReal.
  Module V:=PackReal.
  Module Q:=Nearest.
  Module T:=Sticky.
  Module S:=FloatSeed.
  Module B:=FloatFields.
  Module J:=Wasm_float.FloatSize32.
  Module K:=Wasm_float.FloatSize64.
  Local Open Scope R_scope.
  Definition greater (w:bool) : Prec_gt_0 (W.prec w) :=
    match w as u return Prec_gt_0 (W.prec u) with
      true=>K.prec_gt_0 | false=>J.prec_gt_0 end.
  Definition room (w:bool) : (W.prec w<W.emax w)%Z :=
    match w as u return (W.prec u<W.emax u)%Z with
      true=>K.Hmax | false=>J.Hmax end.
  Definition nearest:=BinarySingleNaN.mode_NE.
  Definition ok w b x (y:W.t w):=
    if Rlt_bool (Rabs (Q.quantize w x)) (V.limit w) then
      V.num w y=Q.quantize w x /\ V.finite w y=true /\ W.sign w y=b
    else B2FF _ _ y=binary_overflow (W.prec w) (W.emax w) nearest b.
  Lemma valid w : Valid_exp (Q.eff w).
  Proof. exact (@FLT_exp_valid (W.emin w) (W.prec w) (greater w)). Qed.
  Lemma relation w b x y : ok w b x y -> V.result w b (Rabs x) y.
  Proof.
    unfold ok,V.result,V.gives,Q.quantize.
    rewrite round_NE_abs by apply valid.
    destruct (Rlt_bool _ _);[intros [-> H];split;[reflexivity|exact H]|].
    intro D. apply B2FF_inj. exact D.
  Qed.
  Definition ofZ w:=IEEE754_extra.BofZ _ _ (greater w) (room w).
  Lemma integer w n : V.result w (n <? 0)%Z (Rabs (IZR n)) (ofZ w n).
  Proof.
    apply relation. exact (IEEE754_extra.BofZ_correct _ _ (greater w) (room w) n).
  Qed.
  Definition convert u w conv (a:W.t u) :=
    IEEE754_extra.Bconv _ _ _ _ (greater w) (room w) conv nearest a.
  Lemma converted u w conv a :
    V.finite u a=true -> V.result w (W.sign u a) (Rabs (V.num u a)) (convert u w conv a).
  Proof.
    intro H. apply relation. exact (IEEE754_extra.Bconv_correct _ _ _ _ (greater w) (room w) conv nearest a H).
  Qed.
  Lemma finite w a : V.finite w a=negb (B.special w a).
  Proof. destruct a;try reflexivity. Qed.
  Lemma abs w b m e prf :
    Rabs (V.num w (W.finite w b m e prf))=IZR (Z.pos m)*T.pow e.
  Proof.
    change (Rabs (F2R (Float radix2 (SpecFloat.cond_Zopp b (Z.pos m)) e))=IZR (Z.pos m)*T.pow e).
    rewrite <-F2R_Zabs. destruct b;reflexivity.
  Qed.
  Lemma initial w a : V.finite w a=true ->
    T.real (S.mant w a) (S.power w a)=Rabs (V.num w a).
  Proof.
    destruct a as [b|b|b p H|b m e H];try discriminate;intro D.

    - change (B754_zero (W.prec w) (W.emax w) b) with (W.zero w b).
      unfold T.real. rewrite (proj1 (S.zero w b)). change (0*T.delta (S.power w (W.zero w b))=Rabs 0).
      rewrite Rabs_R0. ring.
    - change (T.real (S.mant w (W.finite w b m e H)) (S.power w (W.finite w b m e H))=
        Rabs (V.num w (W.finite w b m e H))).
      destruct (S.finite w b m e H) as [X Y0].
      rewrite X,Y0,abs. unfold T.real. rewrite N2Z.inj_mul,mult_IZR,Rmult_assoc.
      change (S.gain w) with (RoundBits.gain w).
      rewrite (proj1 (proj2 (proj2 (RoundBits.sizes w)))),<-Q.scale.
      now replace (e+W.mw w-W.mw w)%Z with e by lia.
  Qed.

  Definition mag w a:=T.real (S.mant w a) (S.power w a).
  Definition signed (b:bool) x:=if b then -x else x.
  Lemma original w a : V.finite w a=true -> V.num w a=signed (W.sign w a) (mag w a).
  Proof.
    intro H. unfold mag. rewrite initial by assumption. destruct a as [b|b|b p P0|b m e P0];try discriminate.
    - change (0=signed b (Rabs 0)). rewrite Rabs_R0. destruct b;unfold signed;ring.
    - change (F2R (Float radix2 (SpecFloat.cond_Zopp b (Z.pos m)) e)=
           signed b (Rabs (V.num w (W.finite w b m e P0)))).
      rewrite abs. destruct b;[apply F2R_Zopp|reflexivity].
  Qed.
  Definition nonzero w a:=V.finite w a=true /\ B.zero w a=false.
  Lemma large w a : nonzero w a -> (0<S.mant w a)%N.
  Proof.
    destruct a as [b|b|b p P0|b m e P0];intros [H D];try discriminate.
    change (0<S.mant w (W.finite w b m e P0))%N.
    rewrite (proj1 (S.finite w b m e P0)).
    apply N.mul_pos_pos;[lia|apply RoundBits.positive].
  Qed.
  Lemma positive w a : nonzero w a -> 0<mag w a.
  Proof.
    intro H. eapply T.positive;[apply (T.exact 2)|exact (large w a H)].
  Qed.
  Lemma absolute b x : 0<=x -> Rabs (signed b x)=x.
  Proof. intro H. destruct b;unfold signed;try rewrite Rabs_Ropp;now apply Rabs_pos_eq. Qed.
End FloatReal.
