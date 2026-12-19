(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export Trial.
Import Words.
(* Integer square root. The shifted radix-four input remains in the
   low 64 bits. The prefix above it is q^2 plus a remainder <=2q. *)
Module RootBits.
  Module D:=Trial.
  Module R0:=Residual.
  Module T:=Sticky.
  Local Open Scope N_scope.
  Definition part a r:=r*4+a/2^62.
  Definition test q:=q*4+1.
  Definition take a r q:=D.take (part a r) (test q).
  Definition digit a r q:=D.digit (part a r) (test q) q.
  Definition rem a r q:=D.rem (part a r) (test q).
  Definition shift a:=a mod 2^62*4.
  Definition packed q r:=q*4+flag (R0.nz r).
  Definition value a r q:=(q*q+r)*2^64+a.
  Lemma limb a : a<2^64 -> a/2^62<4 /\ shift a<2^64 /\ a*4=a/2^62*2^64+shift a.
  Proof.
    intro H. unfold shift. pose proof (N.div_mod a (2^62) ltac:(lia)).
    pose proof (N.mod_lt a (2^62) ltac:(lia)).
    split;[apply N.Div0.div_lt_upper_bound;lia|lia].
  Qed.
  Lemma sqrt_digit a r q :
    a<2^64 -> r<=2*q ->
    rem a r q<=2*digit a r q /\
    digit a r q*digit a r q+rem a r q=(q*q+r)*4+a/2^62.
  Proof.
    intros A0 R1. pose proof (proj1 (limb _ A0)).
    pose proof (D.split_rem (part a r) (test q)) as K.
    unfold digit,rem,D.digit.
    remember (D.rem (part a r) (test q)) as u.
    unfold D.take in *. destruct (N.leb_spec (test q) (part a r));
      unfold part,test in *;cbn [flag] in *;split;nia.
  Qed.
  Lemma next a r q :
    a<2^64 -> r<=2*q ->
    value (shift a) (rem a r q) (digit a r q)=value a r q*4.
  Proof.
    intros H L. unfold value. rewrite (proj2 (sqrt_digit _ _ _ H L)).
    pose proof (proj2 (proj2 (limb _ H))). nia.
  Qed.
  Lemma last a r q x :
    a<2^64 -> r<=2*q ->
    x*2^64=value a r q*4 ->
    x=digit a r q*digit a r q+rem a r q.
  Proof.
    intros H L. rewrite <-(next _ _ _ H L).
    unfold value. pose proof (proj1 (proj2 (limb _ H))).
    set (v:=digit a r q*digit a r q+rem a r q). intro K.
    assert (x*2^64/2^64=v) by (symmetry;apply N.div_unique with (shift a);lia).
    now rewrite N.div_mul in H1 by lia.
  Qed.
  Lemma bounds q r a :
    2^62<=a<2^64 -> a*2^58=q*q+r -> r<=2*q ->
    2^62<=packed q r<2^63.
  Proof.
    intros B0 D0 V0. assert (2^60<=q<2^61).
    { split.
      - destruct (N.lt_ge_cases q (2^60)) as [X|X];[|exact X].
        assert ((q+1)*(q+1)<=2^60*2^60) by (apply N.mul_le_mono;lia). nia.
      - destruct (N.lt_ge_cases q (2^61)) as [X|X];[exact X|].
        assert (2^61*2^61<=q*q) by (apply N.mul_le_mono;lia). nia. }
    unfold packed. pose proof (flag_bound (R0.nz r)). lia.
  Qed.
  Lemma compare q r j :
    r<=2*q -> (0<=j)%Z ->
    (Z.of_N (q*q+r) ?= j*j)%Z=(Z.of_N (packed q r) ?= j*4)%Z.
  Proof.
    intros K L. unfold packed,R0.nz. destruct (N.eqb_spec r 0);cbn [negb flag];
      match goal with |- (?u ?= ?v)%Z=(?x ?= ?y)%Z =>
        destruct (Z.compare_spec u v),(Z.compare_spec x y) end;
      try reflexivity;exfalso;nia.
  Qed.

  Local Open Scope R_scope.
  Lemma scale a i :
    T.real a (2*i)=IZR (Z.of_N (a*2^58))*((4*T.delta i)*(4*T.delta i)).
  Proof.
    unfold T.real,T.delta,T.pow.
    rewrite N2Z.inj_mul,mult_IZR.
    replace (IZR (Z.of_N (2^58))) with (bpow radix2 58)
      by (symmetry;exact (IZR_Zpower radix2 58 ltac:(lia))).
    replace 4 with (bpow radix2 2) by reflexivity.
    rewrite Rmult_assoc,<-!bpow_plus. f_equal. f_equal. lia.
  Qed.
  Lemma model q r a i :
    (a*2^58=q*q+r)%N -> (r<=2*q)%N ->
    T.models 4 (packed q r) i (sqrt (T.real a (2*i))).
  Proof.
    intros H D0 z [j ->].
    pose proof (T.pos i) as X. pose proof (T.pos (2*i)) as P.
    assert (B0:0<=T.real a (2*i)) by (unfold T.real;apply Rmult_le_pos;[apply IZR_le;lia|lra]).
    destruct (Z_lt_ge_dec j 0) as [L|L].
    - rewrite Rcompare_Gt;[symmetry;rewrite Z.compare_gt_iff;lia|].
      pose proof (sqrt_pos (T.real a (2*i))).
      assert (IZR (j*4)<0) by (apply IZR_lt;lia).
      nra.
    - pose proof (Rcompare_sqr (sqrt (T.real a (2*i))) (IZR (j*4)*T.delta i)) as K.
      rewrite !Rabs_pos_eq in K by (first [apply sqrt_pos|
        apply Rmult_le_pos;[apply IZR_le;lia|lra]]).
      rewrite <-K,sqrt_sqrt by exact B0. rewrite scale,H.
      replace ((IZR (j*4)*T.delta i)*(IZR (j*4)*T.delta i))
        with (IZR (j*j)*((4*T.delta i)*(4*T.delta i))) by (rewrite !mult_IZR;ring).
      rewrite Rcompare_mult_r by nra. rewrite Rcompare_IZR. apply compare;lia.
  Qed.
End RootBits.
