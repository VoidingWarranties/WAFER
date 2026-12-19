(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export FloatReal.
Import FloatIssue.
(* A large cancellation can only occur with equal exponents or after
   a single shift. Thus it leaves an exact difference. Smaller aligned
   operands may contain a sticky bit and need at most one left shift. *)
Module AlignBits.
  Module T:=Sticky.
  Module S:=FloatSeed.
  Module R0:=FloatReal.
  Local Open Scope N_scope.
  Definition combine (sub:bool) a b:=if sub then a - b else a + b.
  Definition eval (sub:bool):=if sub then Rminus else Rplus.
  Definition fresh a:=a mod 4=0.
  Definition even a:=a mod 2=0.
  Definition clean a:=(2^62<=a -> fresh a) /\ (2^61<=a -> even a).
  Lemma low a : fresh a -> even a.
  Proof.
    unfold fresh,even. intro H.
    change 4 with (2*2) in H. rewrite N.Div0.mod_mul_r in H.
    apply N.eq_add_0 in H. exact (proj1 H).
  Qed.
  Lemma fresh_mant w u : fresh (S.mant w u).
  Proof.
    unfold S.mant,fresh. rewrite N.Div0.add_mod,N.Div0.mul_mod.
    assert (X:S.gain w mod 4=0) by (destruct w;reflexivity).
    rewrite X,N.mul_0_r. destruct (_ =? 0);reflexivity.
  Qed.
  Lemma preserved a : a<2^63 -> clean a -> clean (T.jam a).
  Proof.
    intros H [X Y0].
    assert (L:T.jam a<2^62) by (apply (T.power _ 62);[lia|exact H]).
    split;[lia|]. intros G.
    assert (D:2^62<=a).
    { destruct (N.lt_ge_cases a (2^62)) as [J|J];[|assumption].
      pose proof (T.power _ 61 ltac:(lia) J). lia. }
    specialize (X D). unfold T.jam,even. unfold fresh in X. rewrite X.
    change (Words.flag (negb (0 =? 0))) with 0. rewrite N.add_0_r. apply N.Div0.mod_mul.
  Qed.
  Lemma divisor a : even a -> (2|Z.of_N a)%Z.
  Proof.
    unfold even. intro D. exists (Z.of_N (a/2)). change 2%Z with (Z.of_N 2). rewrite <- (N2Z.inj_mul _ 2).
    pose proof (N.div_mod a 2 ltac:(lia)). f_equal;lia.
  Qed.
  Lemma precise a k x : T.models 2 a k x -> even a -> x=T.real a k.
  Proof.
    intros H E. unfold T.real. apply Rcompare_Eq_inv. rewrite (H _ (divisor a E)). apply Z.compare_refl.
  Qed.
  Lemma positive a k x : T.models 2 a k x -> (0<x)%R -> 0<a.
  Proof.
    intros H P. destruct (N.eq_dec a 0) as [->|E];[|lia].
    rewrite (precise _ _ _ H eq_refl) in P.
    change (0<0*T.delta k)%R in P. lra.
  Qed.
  Lemma tiny a k d x :
    T.models 2 a d x -> (0<x)%R -> (d<=k)%Z -> a<=1 -> T.models 2 a k x.
  Proof.
    intros H P D L z [j ->]. pose proof (positive _ _ _ H P) as X.
    destruct (Z_le_gt_dec j 0).
    - rewrite Rcompare_Gt;[symmetry;rewrite Z.compare_gt_iff;lia|].
      assert (IZR (j*2)<=0)%R by (apply IZR_le;lia). pose proof (T.pos k). nra.
    - rewrite Rcompare_Lt;[symmetry;rewrite Z.compare_lt_iff;lia|].
      eapply Rlt_le_trans;[apply (T.below _ _ _ _ (j*2) H);[apply Z.divide_factor_r|lia]|].
      apply Rmult_le_compat_l;[apply IZR_le;lia|apply bpow_le;lia].
  Qed.

  Lemma exact sub a b k : b<=a ->
    eval sub (T.real a k) (T.real b k)=T.real (combine sub a b) k.
  Proof.
    intro L. destruct sub;unfold T.real,combine,eval;
      [rewrite N2Z.inj_sub,minus_IZR by lia|rewrite N2Z.inj_add,plus_IZR];ring.
  Qed.
  Local Open Scope R_scope.
  Lemma plus x y z : Rcompare (x+y) z=Rcompare y (z-x).
  Proof.
    replace z with (x+(z-x)) at 1 by ring. apply Rcompare_plus_l.
  Qed.
  Lemma minus x y z : Rcompare (x-y) z=CompOpp (Rcompare y (x-z)).
  Proof.
    rewrite (Rcompare_sym y _),CompOpp_involutive.
    rewrite <-(Rcompare_opp _ _). replace (-z) with (0-z) by ring.
    rewrite <-(Rcompare_plus_r x). f_equal;ring.
  Qed.
  Lemma model sub a b k y :
    T.models 2 b k y -> even a -> (b<=a)%N ->
    T.models 2 (combine sub a b) k (eval sub (T.real a k) y).
  Proof.
    intros H D L z M. rewrite <-(T.exact 2 (combine sub a b) k z M),<-(exact sub a b k L).
    destruct sub;unfold eval,T.real.
    - rewrite !minus. f_equal.
      replace (IZR (Z.of_N a)*T.delta k-IZR z*T.delta k)
        with (IZR (Z.of_N a-z)*T.delta k) by (rewrite minus_IZR;ring).
      rewrite H by (apply Z.divide_sub_r;[apply divisor|];assumption).
      now rewrite Rcompare_mult_r,Rcompare_IZR by apply T.pos.
    - rewrite !plus.
      replace (IZR z*T.delta k-IZR (Z.of_N a)*T.delta k)
        with (IZR (z-Z.of_N a)*T.delta k) by (rewrite minus_IZR;ring).
      rewrite H by (apply Z.divide_sub_r;[|apply divisor];assumption).
      now rewrite Rcompare_mult_r,Rcompare_IZR by apply T.pos.
  Qed.
  Local Open Scope N_scope.
  Theorem normalized s w sign a b k sub x y :
    PackClock.active s States.Normal w sign (combine sub a b) k ->
    (-1022<=k<=1024)%Z -> even a -> clean b -> b<=a ->
    (2^62<=a \/ even b) -> T.models 2 b k x ->
    PackReal.result w sign (eval sub (T.real a k) x) y ->
    NumericPath.calculated s 129 (W.raw w y) 0.
  Proof.
    intros G V E [J L] A0 B0 H Y0. destruct (N.eq_dec (b mod 2) 0) as [R|R].
    - rewrite (precise _ _ _ H R),(exact _ _ _ _ A0) in Y0.
      exact (Normalize.exact _ _ _ _ _ _ G ltac:(lia) Y0).
    - assert (D:2^62<=a) by (unfold even in *;tauto).
      assert (U:b<2^61) by (unfold even in L;lia).
      eapply NumericPath.relax;[exact (Normalize.approx _ _ _ _ _ _ _ G ltac:(lia)
        ltac:(destruct sub;unfold combine;lia) (model sub _ _ _ _ H E A0) Y0)|lia].
  Qed.
End AlignBits.
