(* SPDX-License-Identifier: Apache-2.0 *)
(* Magnitude ordering of binary interchange encodings agrees with
   Flocq's canonical exponents and significands, also at underflow. *)
From Sable Require Export FloatFields.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Words FloatIssue.
Module FloatOrder.
  Module B:=FloatFields.
  Local Open Scope Z_scope.
  Lemma strict w m e n d :
    SpecFloat.bounded (W.prec w) (W.emax w) m e=true ->
    SpecFloat.bounded (W.prec w) (W.emax w) n d=true ->
    e<d -> W.index w m e<W.index w n d.
  Proof.
    intros X Y0 D. destruct (W.bounded _ _ _ X) as [A [X1 Y1]].
    destruct (W.bounded _ _ _ Y0) as [C [X2 Y2]]. pose proof (B.size w).
    unfold W.index. nia.
  Qed.
  Lemma finite w m e n d :
    SpecFloat.bounded (W.prec w) (W.emax w) m e=true ->
    SpecFloat.bounded (W.prec w) (W.emax w) n d=true ->
    (W.index w m e ?= W.index w n d)=
      match (e ?= d) with Eq=>(Z.pos m ?= Z.pos n)|x=>x end.
  Proof.
    intros X Y0. destruct (Z.compare_spec e d);subst.
    - unfold W.index. destruct (Z.compare_spec (Z.pos m) (Z.pos n));[apply Z.compare_eq_iff|apply Z.compare_lt_iff|apply Z.compare_gt_iff];lia.
    - apply Z.compare_lt_iff. now apply strict.
    - apply Z.compare_gt_iff. now apply strict.
  Qed.
  Local Open Scope N_scope.
  Definition judge (unordered zeros sx sy:bool) (c:Datatypes.comparison) :=
    if unordered then None else Some
      (if zeros then Eq else
       if sx then if sy then CompOpp c else Lt else if sy then Gt else c).
  Definition unordered w a b:=W.nan w a || W.nan w b.
  Definition zeros w a b:=B.zero w a && B.zero w b.
  Definition cmp w (a b:W.t w):=Binary.Bcompare _ _ a b.
  Theorem bits w a b :
    cmp w a b=judge (unordered w a b) (zeros w a b)
      (W.sign w a) (W.sign w b) (W.mag w a ?= W.mag w b).
  Proof.
    rewrite <-N2Z.inj_compare,!W.magnitude_ok.
    assert (I:(0<W.inf w)%Z) by (destruct w;reflexivity).
    unfold unordered,zeros.
    destruct a as [x|x|x p H|x m e X],b as [y|y|y q K|y n d Y0];try reflexivity;
      cbn [W.magnitude];try rewrite Z.compare_refl;
      try pose proof (W.finite_range _ _ _ X) as X0;
      try pose proof (W.finite_range _ _ _ Y0) as Y1.
    all:try rewrite (finite _ _ _ _ _ X Y0).
    all:repeat match goal with
       | |- context[(?u ?= ?v)%Z] =>
         first [rewrite (proj2 (Z.compare_lt_iff u v) ltac:(lia))|
                rewrite (proj2 (Z.compare_gt_iff u v) ltac:(lia))]
       end.
    all:destruct x,y;try reflexivity.
    all:unfold cmp,Binary.Bcompare,BinarySingleNaN.Bcompare;
      cbn [Binary.B2BSN BinarySingleNaN.B2SF W.finite SpecFloat.SFcompare];
      destruct (e ?= d)%Z;reflexivity.
  Qed.

  Definition same_sign w a b:=(flag (W.sign w a) =? flag (W.sign w b)).
  Definition equal w a b :=
    zeros w a b || (same_sign w a b && (W.mag w a =? W.mag w b)).
  Definition smaller w a b:=(W.mag w a <? W.mag w b).
  Definition less w a b :=
    negb (equal w a b) && (if negb (same_sign w a b) then W.sign w a
      else xorb (smaller w a b) (W.sign w a)).
  Definition cond r :=
    match r with ROF_eq=>Ceq | ROF_ne=>Cne | ROF_lt=>Clt | ROF_gt=>Cgt | ROF_le=>Cle | ROF_ge=>Cge end.
  Definition key r :=
    match r with ROF_eq=>0 | ROF_ne=>1 | ROF_lt=>2 | ROF_gt=>3 | ROF_le=>4 | ROF_ge=>5 end.
  Definition test (u e l:bool) k :=
    if u then k =? 1 else
    if k =? 0 then e else if k =? 1 then negb e else if k =? 2 then l else
    if k =? 3 then negb l && negb e else if k =? 4 then l || e else negb l.
  Lemma decoded w a b r :
    app_relop (Relop_f r) (W.val w a) (W.val w b)=
    cmp_of_comparison (cond r) (cmp w a b).
  Proof.
    destruct r;try (destruct w;reflexivity).
    transitivity (negb (cmp_of_comparison Ceq (cmp w a b)));[destruct w;reflexivity|].
    destruct (cmp w a b) as [[]|];reflexivity.
  Qed.
  Lemma flags w a b t :
    cmp_of_comparison (cond t) (cmp w a b)=
    test (unordered w a b) (equal w a b) (less w a b) (key t).
  Proof.
    rewrite bits. unfold less,equal,same_sign,smaller.
    destruct (unordered w a b),(zeros w a b),(W.sign w a),(W.sign w b);
      cbn [flag judge];try (destruct t;reflexivity).
    all:destruct (N.compare_spec (W.mag w a) (W.mag w b));
      destruct (N.eqb_spec (W.mag w a) (W.mag w b)),
               (N.ltb_spec (W.mag w a) (W.mag w b));try lia;destruct t;reflexivity.
  Qed.
End FloatOrder.
