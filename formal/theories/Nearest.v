(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export Sticky.
Import FloatIssue.
(* Quantization is first proved against real-valued nearest-even. Neither
   the shift count nor the rounding decision uses a host floating point. *)
Module Nearest.
  Module T:=Sticky.
  Module P:=PackClock.
  Module B:=RoundBits.
  Local Open Scope R_scope.
  Definition choose c n:=match c with Lt=>false|Eq=>Z.odd n|Gt=>true end.
  Lemma one_step x n :
    IZR n<=x<IZR (n+1) ->
    ZnearestE x=(n+Z.of_N (Words.flag (choose (Rcompare (x-IZR n) (/2)) n)))%Z.
  Proof.
    intro L. unfold Znearest. rewrite (Zfloor_imp _ _ L),Z.negb_even.
    rewrite plus_IZR in L.
    destruct (Rcompare_spec (x-IZR n) (/2));unfold choose.
    - symmetry. exact (Z.add_0_r n).
    - rewrite (Zceil_imp (n+1) x) by (rewrite minus_IZR,plus_IZR; lra).
      destruct (Z.odd n);[reflexivity|symmetry;exact (Z.add_0_r n)].
    - rewrite (Zceil_imp (n+1) x) by (rewrite minus_IZR,plus_IZR;lra). reflexivity.
  Qed.
  Lemma computed d a :
    (0<d)%N ->
    choose (Z.of_N a ?= Z.of_N (a/(2*d)*(2*d)+d))%Z (Z.of_N (a/(2*d)))=B.increment d a.
  Proof.
    intro L. unfold B.increment,B.choose. rewrite B.zodd.
    pose proof (N.div_mod a (2*d) ltac:(lia)).
    rewrite (N.mul_comm (a/(2*d))).
    destruct (Z.compare_spec (Z.of_N a) (Z.of_N (2*d*(a/(2*d))+d))),
      (N.ltb_spec d (a mod (2*d))),(N.eqb_spec d (a mod (2*d)));try lia;
      unfold choose;cbn [orb andb];try reflexivity;now destruct (Z.odd _).
  Qed.
  Lemma scaled x u v d a :
    0<u -> v=IZR (Z.of_N (2*d))*u -> (0<d)%N ->
    (forall z:Z,(Z.of_N d|z)%Z -> Rcompare x (IZR z*u)=(Z.of_N a ?= z)%Z) ->
    ZnearestE (x/v)=Z.of_N (a/(2*d)+Words.flag (B.increment d a)).
  Proof.
    intros D V L H. set (q:=(a/(2*d))%N).
    assert (M:0<v).
    { rewrite V. apply Rmult_lt_0_compat;[apply IZR_lt;lia|assumption]. }
    assert (Y:x/v*v=x) by (field;lra).
    assert (I:IZR (Z.of_N q)<=x/v<IZR (Z.of_N q+1)).
    { split.
      - apply Rmult_le_reg_r with v;[exact M|]. rewrite Y.
        apply Rnot_lt_le. intro A0. apply Rcompare_Lt in A0.
        rewrite V,<-Rmult_assoc,<-mult_IZR,H in A0.
        + rewrite Z.compare_lt_iff in A0. rewrite <-N2Z.inj_mul in A0. unfold q in A0.
          rewrite N.mul_comm,<-N2Z.inj_lt in A0. exact (proj1 (N.le_ngt _ _) (N.Div0.mul_div_le _ _) A0).
        + rewrite N2Z.inj_mul. apply Z.divide_mul_r,Z.divide_factor_r.
      - apply Rmult_lt_reg_r with v;[exact M|]. rewrite Y.
        apply Rcompare_Lt_inv. rewrite V,<-Rmult_assoc,<-mult_IZR,H.
        + rewrite Z.compare_lt_iff. change 1%Z with (Z.of_N 1).
          rewrite <-N2Z.inj_add,<-N2Z.inj_mul,<-N2Z.inj_lt. unfold q. rewrite N.mul_comm,N.mul_add_distr_l,N.mul_1_r. clear - L.
          pose proof (N.div_mod a (2*d) ltac:(lia)). pose proof (N.mod_lt a (2*d) ltac:(lia)). lia.
        + rewrite N2Z.inj_mul. apply Z.divide_mul_r,Z.divide_factor_r. }
    rewrite (one_step _ _ I). rewrite N2Z.inj_add. fold q. f_equal. f_equal. f_equal.
    rewrite <-(computed d a L). fold q.
    rewrite <-(Rcompare_plus_r (IZR (Z.of_N q))),<-(Rcompare_mult_r v) by exact M.
    replace (x/v-IZR (Z.of_N q)+IZR (Z.of_N q)) with (x/v) by ring.
    rewrite Y.
    replace ((/2+IZR (Z.of_N q))*v) with (IZR (Z.of_N (q*(2*d)+d))*u)
      by (rewrite V,N2Z.inj_add,N2Z.inj_mul,plus_IZR,mult_IZR,N2Z.inj_mul,mult_IZR;
          change (IZR (Z.of_N 2)) with 2;field).
    rewrite H by (rewrite N2Z.inj_add,!N2Z.inj_mul;apply Z.divide_add_r;[apply Z.divide_mul_r,Z.divide_factor_r|apply Z.divide_refl]).
    reflexivity.
  Qed.

  Definition eff w := SpecFloat.fexp (W.prec w) (W.emax w).
  Definition quantize w:=round radix2 (eff w) ZnearestE.
  Lemma lengths w :
    (P.minimum w=W.emin w+W.mw w)%Z /\
    B.gain w=(2^Z.to_N (62-W.mw w))%N /\
    (4|Z.of_N (B.half w))%Z /\ (0<=W.mw w<=62)%Z.
  Proof.
    destruct w;repeat split;try reflexivity;try (compute;discriminate).
    - exists 128%Z. reflexivity.
    - exists (2^36)%Z. reflexivity.
  Qed.
  Lemma exponent w a k x :
    P.ready w a k -> T.models 4 a k x -> 0<x ->
    cexp radix2 (eff w) x=(k-W.mw w)%Z.
  Proof.
    intros [[L _] [Q K]] H D.
    assert (B0:Rabs x<T.pow (k+1)).
    { rewrite Rabs_right by lra.
      replace (k+1)%Z with (63+k-62)%Z by lia.
      rewrite <-(T.weight k 63 ltac:(lia)). eapply (T.below _ _ _ _ _ H);[exists (2^61)%Z;reflexivity|lia]. }
    unfold cexp,eff,SpecFloat.fexp.
    change (SpecFloat.emin (W.prec w) (W.emax w)) with (W.emin w).
    unfold W.prec. pose proof (proj1 (lengths w)) as E0.
    destruct K as [V| ->].
    - assert (R0:T.pow (k+1-1)<=Rabs x).
      { rewrite Rabs_right by lra.
        replace (k+1-1)%Z with (62+k-62)%Z by lia.
        rewrite <-(T.weight k 62 ltac:(lia)). eapply (T.lower _ _ _ _ _ H);[exists (2^60)%Z;reflexivity|lia]. }
      rewrite (mag_unique _ x _ (conj R0 B0)). lia.
    - pose proof (mag_le_bpow _ x _ ltac:(lra) B0). lia.
  Qed.
  Lemma scale w k :
    T.pow (k-W.mw w)=IZR (Z.of_N (2*B.half w))*T.delta k.
  Proof.
    destruct (lengths w) as [E0 [G [_ K]]]. destruct (B.sizes w) as [_ [_ [J _]]].
    rewrite <-J,G,N2Z.inj_pow,Z2N.id by lia. change (Z.of_N 2) with 2%Z.
    rewrite T.weight by lia. f_equal. lia.
  Qed.
  Lemma correct w a k x :
    P.ready w a k -> T.models 4 a k x -> 0<x ->
    quantize w x=IZR (Z.of_N (B.rounded w a))*T.pow (k-W.mw w).
  Proof.
    intros J H D. unfold quantize,round,scaled_mantissa,F2R. cbn [Fnum Fexp].
    rewrite (exponent _ _ _ _ J H D),bpow_opp. f_equal.
    unfold B.rounded,B.up. rewrite (proj1 (proj2 (proj2 (B.sizes w)))).
    f_equal. apply (scaled x (T.delta k) (T.pow (k-W.mw w)) (B.half w) a);[apply T.pos|apply scale|apply B.sizes|].
    exact (T.coarser _ _ _ _ _ (proj1 (proj2 (proj2 (lengths w)))) H).
  Qed.
End Nearest.
