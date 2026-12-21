(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export FloatReal.
Import FloatIssue.
Module MulDivSpec.
  Module A0:=FloatReal.
  Module V:=PackReal.
  Module B:=FloatFields.
  Local Open Scope R_scope.
  Definition good w : Prec_gt_0 (W.prec w).
  Proof. destruct w;exact eq_refl. Defined.
  Definition large w : BinarySingleNaN.Prec_lt_emax (W.prec w) (W.emax w).
  Proof. destruct w;exact eq_refl. Defined.
  Definition nan_type w:=W.t w->W.t w->{x:W.t w | W.nan w x=true}.
  Definition nan w:nan_type w:=match w as u return nan_type u with
    true=>Wasm_float.FloatSize64.binop_nan|false=>Wasm_float.FloatSize32.binop_nan end.
  Definition operation w (mul:bool) := if mul then
    Bmult _ _ (good w) (large w) (nan w) A0.nearest
    else Bdiv _ _ (good w) (large w) (nan w) A0.nearest.
  Definition eval (mul:bool):=if mul then Rmult else Rdiv.
  Definition sign w a b:=xorb (W.sign w a) (W.sign w b).
  Definition bad w (mul:bool) a b:=FloatOrder.unordered w a b ||
    if mul then B.special w a && B.zero w b || B.special w b && B.zero w a
    else B.zero w a && B.zero w b || B.special w a && B.special w b.
  Definition inf w (mul:bool) a b:=B.special w a || if mul then B.special w b else B.zero w b.
  Definition zero w (mul:bool) a b:=B.zero w a || if mul then B.zero w b else B.special w b.
  Definition fast w mul a b:=bad w mul a b || inf w mul a b || zero w mul a b.
  Definition output w mul a b:=
    if bad w mul a b then W.qnan w else
    if inf w mul a b then W.infinity w (sign w a b) else
    if zero w mul a b then W.zero w (sign w a b) else operation w mul a b.
  Definition kind (mul:bool):=Binop_f (if mul then BOF_mul else BOF_div).
  Lemma semantic w mul a b :
    app_binop (kind mul) (W.val w a) (W.val w b)=Some (W.val w (output w mul a b)).
  Proof.
    destruct w,mul;destruct a as [s|s|s p P|s m e H],b as [t|t|t q Q|t n f J];
      try reflexivity;destruct s,t;reflexivity.
  Qed.
  Lemma slow w mul a b : fast w mul a b=false ->
    A0.nonzero w a /\ A0.nonzero w b /\ output w mul a b=operation w mul a b.
  Proof.
    unfold fast. rewrite !orb_false_iff. intros [[D H] J]. unfold output. rewrite D,H,J.
    unfold inf in H. unfold zero in J. rewrite orb_false_iff in H,J.
    unfold A0.nonzero. rewrite !A0.finite. destruct mul;cbv iota in H,J;destruct H as [H1 H2],J as [J1 J2];rewrite H1,H2,J1,J2;repeat split.
  Qed.
  Lemma signed w b x y :
    (if Rlt_bool (Rabs (Nearest.quantize w x)) (V.limit w) then
       V.num w y=Nearest.quantize w x /\ V.finite w y=true /\
       (W.nan w y=false -> W.sign w y=b)
     else B2FF _ _ y=binary_overflow (W.prec w) (W.emax w) A0.nearest b)
     -> A0.ok w b x y.
  Proof.
    unfold A0.ok. destruct (Rlt_bool _ _);[|tauto].
    intros [D [H Q]]. split;[exact D|]. split;[exact H|].
    apply Q. destruct y;try discriminate;reflexivity.
  Qed.
  Lemma product w a b : A0.nonzero w a -> A0.nonzero w b ->
    A0.ok w (sign w a b) (V.num w a*V.num w b) (operation w true a b).
  Proof.
    intros [X _] [Y _]. apply signed.
    pose proof (Bmult_correct _ _ (good w) (large w) (nan w) A0.nearest a b) as H.
    unfold V.finite in X,Y. rewrite X,Y in H. exact H.
  Qed.
  Lemma quotient w a b : A0.nonzero w a -> A0.nonzero w b ->
    A0.ok w (sign w a b) (V.num w a/V.num w b) (operation w false a b).
  Proof.
    intros [X _] Y. apply signed.
    assert (D:V.num w b<>0).
    { pose proof (A0.positive _ _ Y). rewrite (A0.original _ _ (proj1 Y)).
      unfold A0.signed. destruct (W.sign w b);lra. }
    pose proof (Bdiv_correct _ _ (good w) (large w) (nan w) A0.nearest a b D) as H.
    unfold V.finite in X. rewrite X in H. exact H.
  Qed.
  Lemma result w mul a b : fast w mul a b=false ->
    V.result w (sign w a b) (eval mul (A0.mag w a) (A0.mag w b)) (output w mul a b).
  Proof.
    intro H. destruct (slow _ _ _ _ H) as [X [Y ->]].
    unfold A0.mag. rewrite (A0.initial _ _ (proj1 X)),(A0.initial _ _ (proj1 Y)).
    destruct mul;unfold eval.
    - rewrite <-Rabs_mult. apply A0.relation. now apply product.
    - unfold Rdiv. rewrite <-Rabs_inv,<-Rabs_mult. apply A0.relation. now apply quotient.
  Qed.
End MulDivSpec.
