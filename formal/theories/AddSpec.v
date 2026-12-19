(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export AddMagnitude MulDivSpec.
Import FloatIssue.
Module AddSpec.
  Module M:=MulDivSpec.
  Module R0:=FloatReal.
  Module V:=PackReal.
  Module A0:=AddMagnitude.
  Module O:=FloatOrder.
  Module B:=FloatFields.
  Module L:=AlignBits.
  Local Open Scope N_scope.
  Definition operation w (sub:bool) := if sub then
    Bminus _ _ (M.good w) (M.large w) (M.nan w) R0.nearest
    else Bplus _ _ (M.good w) (M.large w) (M.nan w) R0.nearest.
  Definition invalid w sub a b:=O.unordered w a b ||
    (B.special w a && B.special w b && A0.minus w sub a b).
  Definition fast w sub a b:=invalid w sub a b || B.special w a || B.special w b ||
    O.zeros w a b || B.zero w a || B.zero w b || A0.cancel w sub a b.
  Definition output w sub a b:=
    let sy:=A0.sign sub (W.sign w b) in
    if invalid w sub a b then W.qnan w else
    if B.special w a then W.infinity w (W.sign w a) else
    if B.special w b then W.infinity w sy else
    if O.zeros w a b then W.zero w (W.sign w a && sy) else
    if B.zero w a then W.signed w sy b else
    if B.zero w b then a else
    if A0.cancel w sub a b then W.zero w false else operation w sub a b.
  Definition kind (sub:bool):=Binop_f (if sub then BOF_sub else BOF_add).
  Lemma pair w sub s m e p t n f q :
    let a:=W.finite w s m e p in let b:=W.finite w t n f q in
    app_binop (kind sub) (W.val w a) (W.val w b)=Some (W.val w (output w sub a b)).
  Proof.
    intros a b.
    change (app_binop (kind sub) (W.val w a) (W.val w b)=
      Some (W.val w (if A0.cancel w sub a b then W.zero w false else operation w sub a b))).
    unfold a,b. rewrite <-(A0.cancellation w sub s m e p t n f q).
    destruct w,sub,t;reflexivity.
  Qed.
  Lemma semantic w sub a b :
    app_binop (kind sub) (W.val w a) (W.val w b)=Some (W.val w (output w sub a b)).
  Proof.
    destruct a as [s|s|s p P|s m e H],b as [t|t|t q Q|t n f J].
    16:apply pair.
    all:destruct w,sub;try reflexivity;destruct s,t;reflexivity.
  Qed.
  Lemma slow w sub a b : fast w sub a b=false ->
    R0.nonzero w a /\ R0.nonzero w b /\ A0.cancel w sub a b=false /\
    output w sub a b=operation w sub a b.
  Proof.
    unfold fast. rewrite !orb_false_iff. intros [[[[[[D H] J] K] X] Y0] Z].
    unfold output,R0.nonzero. rewrite !R0.finite,D,H,J,K,X,Y0,Z. auto.
  Qed.
  Definition value w sub a b:=L.eval sub (V.num w a) (V.num w b).
  Definition sgn w sub a b:=
    if A0.swap w a b then A0.sign sub (W.sign w b) else W.sign w a.
  Definition magnitude w sub a b:=
    let f:=L.eval (A0.minus w sub a b) in
    if A0.swap w a b then f (R0.mag w b) (R0.mag w a) else f (R0.mag w a) (R0.mag w b).
  Lemma positive w sub a b :
    fast w sub a b=false -> (0<magnitude w sub a b)%R.
  Proof.
    intro H. destruct (slow _ _ _ _ H) as [X [Y0 [D _]]].
    unfold magnitude,A0.swap,O.smaller. unfold A0.cancel in D.
    destruct (N.ltb_spec (W.mag w a) (W.mag w b)).
    - apply A0.strict;[assumption|assumption|lia|now rewrite N.eqb_sym].
    - exact (A0.strict _ _ _ _ X Y0 ltac:(lia) D).
  Qed.
  Lemma signed w sub a b :
    fast w sub a b=false ->
    value w sub a b=R0.signed (sgn w sub a b) (magnitude w sub a b).
  Proof.
    intro H. destruct (slow _ _ _ _ H) as [X [Y0 _]].
    unfold value,sgn,magnitude. rewrite (R0.original _ _ (proj1 X)),(R0.original _ _ (proj1 Y0)).
    unfold A0.minus,A0.different,A0.sign. destruct sub,(A0.swap w a b),(W.sign w a),(W.sign w b);
      cbn [xorb negb R0.signed L.eval];ring.
  Qed.

  Local Open Scope R_scope.
  Definition specification w sub a b (y:W.t w) :=
    let x:=value w sub a b in
    let sx:=W.sign w a in let sy:=A0.sign sub (W.sign w b) in
    if Rlt_bool (Rabs (Nearest.quantize w x)) (V.limit w) then
      V.num w y=Nearest.quantize w x /\ V.finite w y=true /\
      W.sign w y=match Rcompare x 0 with Lt=>true|Gt=>false|Eq=>sx && sy end
    else B2FF _ _ y=binary_overflow (W.prec w) (W.emax w) R0.nearest sx /\ sx=sy.
  Lemma operation_ok w sub a b :
    fast w sub a b=false -> specification w sub a b (output w sub a b).
  Proof.
    intro H. destruct (slow _ _ _ _ H) as [[X _] [[Y0 _] [_ ->]]].
    destruct sub;[exact (Bminus_correct _ _ (M.good w) (M.large w) (M.nan w) R0.nearest a b X Y0)|
      exact (Bplus_correct _ _ (M.good w) (M.large w) (M.nan w) R0.nearest a b X Y0)].
  Qed.
  Theorem result w sub a b :
    fast w sub a b=false -> V.result w (sgn w sub a b) (magnitude w sub a b) (output w sub a b).
  Proof.
    intro H. pose proof (positive _ _ _ _ H) as D. pose proof (signed _ _ _ _ H) as E0.
    assert (J:Rabs (value w sub a b)=magnitude w sub a b) by (rewrite E0;apply R0.absolute;lra).
    rewrite <-J. apply R0.relation. pose proof (operation_ok _ _ _ _ H) as K.
    unfold specification in K. cbv zeta in K. unfold R0.ok.
    destruct (Rlt_bool (Rabs _) _) eqn:O0.
    - destruct K as [X0 [Y0 R]]. split;[exact X0|]. split;[exact Y0|]. rewrite R,E0.
      unfold R0.signed. destruct (sgn w sub a b);[rewrite Rcompare_Lt|rewrite Rcompare_Gt];try reflexivity;lra.
    - destruct K as [R S0]. rewrite R. unfold sgn. now rewrite <-S0;destruct (A0.swap w a b).
  Qed.
End AddSpec.
