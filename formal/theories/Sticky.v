(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export PackClock.
Import FloatIssue.
(* A grid of exact comparisons. Bits below the grid can be collapsed
   to one sticky bit without losing a tie, even after one left shift. *)
Module Sticky.
  Local Open Scope R_scope.
  Definition pow:=bpow radix2.
  Definition delta k:=pow (k-62).
  Definition real a k:=IZR (Z.of_N a)*delta k.
  Definition models (p:Z) a k x :=
    forall z:Z,(p|z)%Z -> Rcompare x (IZR z*delta k)=(Z.of_N a ?= z)%Z.
  Lemma pos k : 0<delta k.
  Proof. apply bpow_gt_0. Qed.
  Lemma next k : delta (k+1)=2*delta k.
  Proof.
    unfold delta,pow. replace (k+1-62)%Z with (1+(k-62))%Z by lia.
    rewrite bpow_plus,bpow_1. reflexivity.
  Qed.
  Lemma prev k : 2*delta (k-1)=delta k.
  Proof. rewrite <-next. now replace (k-1+1)%Z with k by lia. Qed.
  Lemma weight k n : (0<=n)%Z -> IZR (2^n)*delta k=pow (n+k-62).
  Proof.
    intros P. unfold delta,pow.
    change 2%Z with (radix_val radix2). rewrite (IZR_Zpower radix2 _ P),<-bpow_plus. f_equal. lia.
  Qed.
  Lemma exact p a k : models p a k (real a k).
  Proof.
    intros z P. unfold real. rewrite Rcompare_mult_r by apply pos. apply Rcompare_IZR.
  Qed.
  Lemma coarser p q a k x : (p|q)%Z -> models p a k x -> models q a k x.
  Proof. intros D H z V. apply H. eapply Z.divide_trans;eassumption. Qed.
  Lemma four a k x : models 2 a k x -> models 4 a k x.
  Proof. apply coarser. exists 2%Z. reflexivity. Qed.
  Lemma below p a k x z : models p a k x -> (p|z)%Z -> (Z.of_N a < z)%Z ->
    x<IZR z*delta k.
  Proof. intros H V L. apply Rcompare_Lt_inv. rewrite H by assumption. now apply Z.compare_lt_iff. Qed.
  Lemma lower p a k x z : models p a k x -> (p|z)%Z -> (z <= Z.of_N a)%Z ->
    IZR z*delta k<=x.
  Proof.
    intros H D L. apply Rnot_lt_le. intro M. apply Rcompare_Lt in M.
    rewrite (H z D) in M. apply Z.compare_lt_iff in M. exact (proj1 (Z.le_ngt _ _) L M).
  Qed.
  Lemma positive p a k x : models p a k x -> (0<a)%N -> 0<x.
  Proof.
    intros H D. specialize (H 0%Z (Z.divide_0_r _)).
    apply Rcompare_Gt_inv. rewrite Rmult_0_l in H. rewrite H. apply Z.compare_gt_iff. lia.
  Qed.
  Lemma multiply x y : (2*x ?= 2*y)%Z=(x ?= y)%Z.
  Proof.
    destruct (Z.compare_spec (2*x) (2*y)),(Z.compare_spec x y);try reflexivity;lia.
  Qed.
  Lemma left a k x : models 2 a k x -> models 4 (a*2) (k-1) x.
  Proof.
    intros H z [j ->]. replace (j*4)%Z with (2*(j*2))%Z by ring.
    rewrite mult_IZR. replace (IZR 2*IZR (j*2)*delta (k-1)) with (IZR (j*2)*delta k)
      by (rewrite <-(prev k) at 1;ring).
    rewrite H by apply Z.divide_factor_r. rewrite N2Z.inj_mul.
    replace (Z.of_N a*Z.of_N 2)%Z with (2*Z.of_N a)%Z by (change (Z.of_N 2) with 2%Z;ring).
    now rewrite multiply.
  Qed.
  Lemma double a k : real (a*2) (k-1)=real a k.
  Proof.
    unfold real. rewrite N2Z.inj_mul,mult_IZR,Rmult_assoc. change (IZR (Z.of_N 2)) with 2. rewrite prev. reflexivity.
  Qed.

  Local Open Scope N_scope.
  Definition jam a := a/4*2 + Words.flag (negb (a mod 4 =? 0)).
  Lemma jam_compare a j :
    (Z.of_N (jam a) ?= j*2)%Z=(Z.of_N a ?= 2*(j*2))%Z.
  Proof.
    pose proof (N.div_mod a 4 ltac:(lia)). pose proof (N.mod_lt a 4 ltac:(lia)).
    unfold jam. remember (a/4) as q. remember (a mod 4) as r. clear Heqq Heqr. assert (r=0 \/ r=1 \/ r=2 \/ r=3) as [->|[->|[->| ->]]] by lia;cbn [N.eqb negb Words.flag];
      match goal with |- (?q ?= _)%Z=_ => destruct (Z.compare_spec q (j*2)) end;destruct (Z.compare_spec (Z.of_N a) (2*(j*2)));
      try reflexivity;exfalso;lia.
  Qed.
  Lemma right a k x : models 4 a k x -> models 2 (jam a) (k+1) x.
  Proof.
    intros H z [j ->]. rewrite jam_compare,next.
    replace (IZR (j*2)*(2*delta k))%R with (IZR (2*(j*2))*delta k)%R by (rewrite mult_IZR;ring).
    apply H. exists j. ring.
  Qed.
  Lemma small a : 2^62<=a<2^64 -> 2^61<=jam a<2^63.
  Proof.
    intro H. pose proof (N.div_mod a 4 ltac:(lia)). pose proof (N.mod_lt a 4 ltac:(lia)).
    assert (2^60<=a/4) by (apply N.div_le_lower_bound;lia).
    assert (a/4<2^62) by (apply N.Div0.div_lt_upper_bound;lia).
    unfold jam. pose proof (Words.flag_bound (negb (a mod 4 =? 0))). lia.
  Qed.
  Lemma decreases a : 1<a -> jam a<a /\ 0<jam a.
  Proof.
    intro H. pose proof (N.div_mod a 4 ltac:(lia)). pose proof (N.mod_lt a 4 ltac:(lia)).
    unfold jam. remember (a/4) as u. remember (a mod 4) as r. clear Hequ Heqr.
    destruct (N.eqb_spec r 0);cbn [negb Words.flag];destruct u;lia.
  Qed.
  Lemma power a n : 1<=n -> a<2^(n+1) -> jam a<2^n.
  Proof.
    intros H D. replace (n+1) with ((n-1)+2) in D by lia.
    replace n with (n-1+1) at 1 by lia. rewrite N.pow_add_r in D|-*.
    pose proof (N.div_mod a 4 ltac:(lia)). pose proof (N.mod_lt a 4 ltac:(lia)).
    assert (a/4 < 2^(n-1)) by (apply N.Div0.div_lt_upper_bound;lia).
    unfold jam. pose proof (Words.flag_bound (negb (a mod 4 =? 0))). lia.
  Qed.
  Lemma multiple a : a mod 4=0 -> jam a=a/2 /\ a=jam a*2.
  Proof.
    intro H. pose proof (N.div_mod a 4 ltac:(lia)). unfold jam. rewrite H.
    change (Words.flag (negb (0 =? 0))) with 0. split;[apply N.div_unique with 0|];lia.
  Qed.
End Sticky.
