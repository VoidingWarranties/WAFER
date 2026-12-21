(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export IntegralReal.
Import FloatIssue IntegralReal Words.
Module IntegralGrid.
  Module R0:=RoundBits.
  Local Open Scope R_scope.
  Definition more d a:=match d with down=>false |up=>negb (a mod 4 =? 0)%N
                           |even=>R0.increment 2 a end.
  Definition end_value d a:=(a/4+flag (more d a))%N.
  Lemma quarter : T.delta 60=/4.
  Proof. reflexivity. Qed.
  Lemma base z : IZR (Z.of_N (z*4))*T.delta 60=IZR (Z.of_N z).
  Proof.
    rewrite N2Z.inj_mul,mult_IZR,quarter. change (IZR (Z.of_N 4)) with 4. field.
  Qed.
  Lemma floor a x :
    T.models 2 a 60 x -> IZR (Z.of_N (a/4))<=x<IZR (Z.of_N (a/4)+1).
  Proof.
    intro H. split.
    - rewrite <-base. eapply T.lower;[exact H|rewrite N2Z.inj_mul;exists (Z.of_N (a/4)*2)%Z;
        change (Z.of_N 4) with 4%Z;ring|].
      rewrite N.mul_comm. apply N2Z.inj_le,N.Div0.mul_div_le.
    - change 1%Z with (Z.of_N 1). rewrite <-N2Z.inj_add,<-base.
      eapply T.below;[exact H|rewrite N2Z.inj_mul;exists (Z.of_N (a/4+1)*2)%Z;
        change (Z.of_N 4) with 4%Z;ring|].
      apply N2Z.inj_lt. pose proof (N.div_mod a 4 ltac:(lia)). pose proof (N.mod_lt a 4 ltac:(lia)). lia.
  Qed.
  Lemma equality a x : T.models 2 a 60 x ->
    Req_bool x (IZR (Z.of_N (a/4)))=(a mod 4 =? 0)%N.
  Proof.
    intro H. rewrite <-base. specialize (H (Z.of_N (a/4*4))).
    assert (K:(2|Z.of_N (a/4*4))%Z)
      by (rewrite N2Z.inj_mul;exists (Z.of_N (a/4)*2)%Z;change (Z.of_N 4) with 4%Z;ring).
    specialize (H K).
    pose proof (N.div_mod a 4 ltac:(lia)). destruct (Req_bool_spec x (IZR (Z.of_N (a/4*4))*T.delta 60)),
      (N.eqb_spec (a mod 4) 0);try reflexivity.
    - rewrite Rcompare_Eq in H by assumption. symmetry in H. rewrite Z.compare_eq_iff in H. lia.
    - assert (D:Z.of_N a=Z.of_N (a/4*4)) by (apply f_equal;lia).
      rewrite (proj2 (Z.compare_eq_iff _ _) D) in H.
      apply Rcompare_Eq_inv in H. congruence.
  Qed.
  Theorem whole_value d a x :
    T.models 2 a 60 x -> whole d x=Z.of_N (end_value d a).
  Proof.
    intro H. destruct d.
    - exact (eq_trans (Zfloor_imp _ _ (floor _ _ H)) (f_equal Z.of_N (eq_sym (N.add_0_r _)))).
    - rewrite (formula _ _ _ (floor _ _ H)). unfold end_value,adjust,more.
      now rewrite (equality _ _ H),N2Z.inj_add.
    - unfold whole,end_value,more. replace x with (x/1) at 1 by field.
      apply (Q.scaled x (T.delta 60) 1 2 a);[apply T.pos| |reflexivity|exact H].
      change (1=4*T.delta 60). rewrite quarter. field.
  Qed.

  Lemma early a k x : T.models 2 a k x -> (a<=1)%N -> (k<=60)%Z ->
    0<x -> T.models 2 a 60 x.
  Proof.
    intros H L K P z [j ->].
    assert (A0:a=1%N).
    { destruct (N.eq_dec a 0) as [->|E];[|lia].
      specialize (H 0%Z (Z.divide_0_r _)). change (Rcompare x (0*T.delta k)=Eq) in H.
      rewrite Rmult_0_l in H. apply Rcompare_Eq_inv in H. lra. }
    destruct (Z_le_gt_dec j 0).
    - rewrite Rcompare_Gt;[symmetry;rewrite Z.compare_gt_iff;lia|].
      assert (IZR (j*2)<=0) by (apply IZR_le;lia). pose proof (T.pos 60). nra.
    - rewrite Rcompare_Lt;[symmetry;rewrite Z.compare_lt_iff;lia|].
      eapply Rlt_le_trans;[apply (T.below _ _ _ _ (j*2) H);[apply Z.divide_factor_r|lia]|].
      apply Rmult_le_compat_l;[apply IZR_le;lia|apply bpow_le;lia].
  Qed.
  Lemma completed d a x :
    T.models 2 a 60 x -> T.real (end_value d a*4) 60=IZR (whole d x).
  Proof. intro H. rewrite (whole_value d _ _ H). apply base. Qed.
End IntegralGrid.
