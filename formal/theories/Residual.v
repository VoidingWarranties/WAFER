(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export FloatReal.
Import Words.
(* Preserve the quotient comparisons used for rounding. The bottom
   bit is the OR of the quotient LSB and the nonzero remainder. *)
Module Residual.
  Module T:=Sticky.
  Local Open Scope N_scope.
  Definition nz r:=negb (r =? 0).
  Definition odd:=RoundBits.odd.
  Definition collect q (s:bool):=q/2*2+flag (s || odd q).
  Definition agrees u x d :=
    forall j:Z,(Z.of_N u ?= j*2)%Z=(Z.of_N x ?= j*2*Z.of_N d)%Z.
  Lemma zero r : nz r=false <-> r=0.
  Proof. unfold nz. now rewrite negb_false_iff,N.eqb_eq. Qed.
  Lemma low q : q=q/2*2+flag (odd q).
  Proof. unfold odd. rewrite <-RoundBits.odd_bit,N.mul_comm. apply N.div_mod;lia. Qed.
  Lemma join q r d : r<d -> nz (q mod 2*d+r)=nz r || odd q.
  Proof.
    intro L. unfold odd,RoundBits.odd,nz.
    destruct (N.eqb_spec (q mod 2*d+r) 0),(N.eqb_spec r 0),(N.eqb_spec (q mod 2) 0);
      try reflexivity;nia.
  Qed.
  Lemma view q r x d : x=q*d+r -> r<d -> agrees (collect q (nz r)) x d.
  Proof.
    intros X H j. subst x. unfold collect. pose proof (low q) as L.
    unfold nz. destruct (N.eqb_spec r 0),(odd q);cbn [flag negb orb] in *;
      match goal with |- (?u ?= ?v)%Z=(?x ?= ?y)%Z=>
          destruct (Z.compare_spec u v),(Z.compare_spec x y) end;
      try reflexivity;exfalso;nia.
  Qed.

  Lemma bound u x d : agrees u x d -> 2^61*d<=x -> 2^61<=u.
  Proof.
    intros H L. specialize (H (2^60)%Z).
    replace (2^60*2)%Z with (Z.of_N (2^61)) in H by reflexivity.
    rewrite <-N2Z.inj_mul in H.
    destruct (N.lt_ge_cases u (2^61)) as [D|D];[|exact D].
    assert ((Z.of_N u ?= Z.of_N (2^61))%Z=Lt) by (rewrite Z.compare_lt_iff;lia).
    rewrite H,Z.compare_lt_iff in H0. apply N2Z.inj_lt in H0. lia.
  Qed.
  Local Open Scope R_scope.
  Definition scaled x d k:=IZR (Z.of_N x)/IZR (Z.of_N d)*T.delta k.
  Lemma model u x d k :
    agrees u x d -> (0<d)%N -> T.models 2 u k (scaled x d k).
  Proof.
    intros X D z [j ->]. unfold scaled.
    rewrite Rcompare_mult_r by apply T.pos. rewrite X.
    assert (M:0<IZR (Z.of_N d)) by (apply IZR_lt;lia).
    rewrite <-(Rcompare_mult_r _ _ _ M).
    replace (IZR (Z.of_N x)/IZR (Z.of_N d)*IZR (Z.of_N d))
      with (IZR (Z.of_N x)) by (field;lra).
    rewrite <-mult_IZR. apply Rcompare_IZR.
  Qed.
  Lemma power : IZR (Z.of_N (2^62))=T.pow 62.
  Proof.
    change (IZR (radix2^62)=bpow radix2 62). exact (IZR_Zpower radix2 62 ltac:(lia)).
  Qed.
  Lemma product a b i j :
    scaled (a * b) (2^62) (i+j)=T.real a i*T.real b j.
  Proof.
    unfold scaled,T.real. rewrite N2Z.inj_mul,mult_IZR,power.
    replace (T.delta (i+j)) with (T.delta i*T.delta j*T.pow 62).
    - field. pose proof (bpow_gt_0 radix2 62). unfold T.pow. lra.
    - unfold T.delta,T.pow. rewrite <-!bpow_plus. f_equal. lia.
  Qed.
  Lemma quotient a b i j :
    (0<b)%N ->
    scaled (a*2^62) b (i-j)=T.real a i/T.real b j.
  Proof.
    intro H. unfold scaled,T.real. rewrite N2Z.inj_mul,mult_IZR,power.
    replace (T.delta i) with (T.pow 62*T.delta (i-j)*T.delta j).
    - field. split;[pose proof (T.pos j);lra|].
      assert (0<IZR (Z.of_N b)) by (apply IZR_lt;lia). lra.
    - unfold T.delta,T.pow. rewrite <-!bpow_plus. f_equal. lia.
  Qed.
End Residual.
