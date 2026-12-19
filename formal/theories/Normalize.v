(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From Sable Require Export NormalClock.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
(* Termination uses the width of A, independently of the distance to
   the smallest exponent. Very small magnitudes are emitted early. *)
Module Normalize.
  Module T:=Sticky.
  Module P:=PackClock.
  Module V:=PackReal.
  Module C0:=NormalClock.
  Local Open Scope N_scope.
  Local Opaque Clock.next step.
  Lemma early a k w b x y :
    T.models 4 a k x -> a<=1 -> (k<P.minimum w)%Z -> (0<x)%R ->
    V.result w b x y -> W.raw w y=W.raw w (W.zero w b).
  Proof.
    intros J A0 K H. apply V.under. split;[exact H|].
    eapply Rlt_le_trans;[apply (T.below _ _ _ _ 4 J);[apply Z.divide_refl|lia]|].
    apply Rmult_le_compat_l;[lra|apply bpow_le;lia].
  Qed.
  Lemma denormal n s w b a k x y :
    P.active s Denorm w b a k -> (-3900<=k<=3800)%Z ->
    (k<=P.minimum w)%Z \/ 2^62<=a -> a<2^63 ->
    a<2^(N.of_nat n+1) -> T.models 4 a k x -> (0<x)%R ->
    V.result w b x y ->
    calculated s (n+4) (W.raw w y) 0.
  Proof.
    revert s a k. induction n as [|n IH];intros s a k G B0 M D L H X R0;
      pose proof (C0.denormalize _ _ _ _ _ G ltac:(unfold Exponent.valid;lia)) as J;
      pose proof (tick (fire _ _ (P.live _ _ _ _ _ _ G))) as O;
      unfold C0.denormal in J;destruct (Z.ltb_spec k (P.minimum w)) as [K|K].
    - change (a<2) in L. rewrite (proj2 (N.ltb_ge 1 a) ltac:(lia)) in J.
      rewrite (early _ _ _ _ _ _ H ltac:(lia) K X R0).
      eapply NumericPath.relax;[exact (C0.emit _ _ _ _ _ _ G ltac:(discriminate) J)|lia].
    - apply (NumericPath.extend _ 1 _ 3 _ _ O).
      eapply (V.calculate _ w b a k x y);[eapply C0.switch;[exact G|discriminate|exact J]|
        unfold P.ready;lia|lia|exact H|exact X|exact R0].
    - destruct (N.ltb_spec 1 a) as [U0|U0].
      + apply (NumericPath.extend _ 1 _ (n+4) _ _ O).
        eapply (IH _ (T.jam a) (k+1)%Z).
        * exact (C0.right _ _ _ _ _ _ G ltac:(discriminate) J).
        * pose proof (P.size w). lia.
        * left. lia.
        * pose proof (T.decreases a U0). lia.
        * rewrite Nat2N.inj_succ in L. replace (N.succ (N.of_nat n)) with (N.of_nat n+1) in L by lia.
          apply T.power;[lia|exact L].
        * exact (T.four _ _ _ (T.right _ _ _ H)).
        * exact X.
        * exact R0.
      + rewrite (early _ _ _ _ _ _ H U0 K X R0).
        eapply NumericPath.relax;[exact (C0.emit _ _ _ _ _ _ G ltac:(discriminate) J)|lia].
    - eapply NumericPath.relax;[apply (NumericPath.extend _ 1 _ 3 _ _ O)|lia].
      eapply (V.calculate _ w b a k x y);[eapply C0.switch;[exact G|discriminate|exact J]|
        unfold P.ready;lia|lia|exact H|exact X|exact R0].
  Qed.

  Lemma start s w b a k x y :
    P.active s Normal w b a k -> (-3900<=k<=3800)%Z ->
    2^62<=a<2^63 -> T.models 4 a k x -> V.result w b x y ->
    calculated s 67 (W.raw w y) 0.
  Proof.
    intros G K L H Y0. pose proof (P.live _ _ _ _ _ _ G) as V0.
    pose proof (C0.normalize s a V0 (P.mant _ _ _ _ _ _ G)) as J.
    unfold C0.normal in J.
    rewrite (proj2 (N.eqb_neq a 0) ltac:(lia)),(proj2 (N.leb_gt (2^63) a) ltac:(lia)),
      (proj2 (N.leb_le (2^62) a) ltac:(lia)) in J.
    apply (NumericPath.extend _ 1 _ 66 _ _ (tick (fire _ _ V0))).
    exact (denormal 62 _ _ _ _ _ _ _ (C0.switch _ _ _ _ _ _ _ G ltac:(discriminate) J)
      K (or_intror (proj1 L)) (proj2 L) (proj2 L) H (T.positive _ _ _ _ H ltac:(lia)) Y0).
  Qed.
  Lemma carry s w b a k x y :
    P.active s Normal w b a k -> (-3800<=k<=3700)%Z ->
    2^63<=a<2^64 -> T.models 4 a k x -> V.result w b x y ->
    calculated s 68 (W.raw w y) 0.
  Proof.
    intros G K L H Y0. pose proof (P.live _ _ _ _ _ _ G) as V0.
    pose proof (C0.normalize s a V0 (P.mant _ _ _ _ _ _ G)) as J.
    unfold C0.normal in J.
    rewrite (proj2 (N.eqb_neq a 0) ltac:(lia)),(proj2 (N.leb_le (2^63) a) ltac:(lia)) in J.
    apply (NumericPath.extend _ 1 _ 67 _ _ (tick (fire _ _ V0))).
    eapply (start _ _ _ _ _ _ _ (C0.right _ _ _ _ _ _ G ltac:(discriminate) J));
      [lia| |exact (T.four _ _ _ (T.right _ _ _ H))|exact Y0].
    split;[|exact (proj2 (T.small a ltac:(lia)))].
    assert (2^61<=a/4) by (apply N.div_le_lower_bound;lia). unfold T.jam. lia.
  Qed.
  Lemma shift s w b a k :
    P.active s Normal w b a k -> 0<a<2^62 ->
    P.active (step s) Normal w b (a*2) (k-1).
  Proof.
    intros G L. pose proof (P.live _ _ _ _ _ _ G) as V0.
    pose proof (C0.normalize s a V0 (P.mant _ _ _ _ _ _ G)) as J.
    unfold C0.normal in J.
    rewrite (proj2 (N.eqb_neq a 0) ltac:(lia)),(proj2 (N.leb_gt (2^63) a) ltac:(lia)),
      (proj2 (N.leb_gt (2^62) a) ltac:(lia)) in J.
    exact (C0.left _ _ _ _ _ _ G ltac:(discriminate) J ltac:(lia)).
  Qed.
  Lemma exact_small n s w b a k y :
    P.active s Normal w b a k -> (-3900+Z.of_nat n<=k<=3700)%Z ->
    0<a<2^63 -> 2^62<=a*2^N.of_nat n -> V.result w b (T.real a k) y ->
    calculated s (n+67) (W.raw w y) 0.
  Proof.
    revert s a k. induction n as [|n IH];intros s a k G K L H Y0.
    - change (2^62<=a*1) in H. eapply start;[exact G|lia|lia|apply T.exact|exact Y0].
    - destruct (N.lt_ge_cases a (2^62)) as [D|D].
      + apply (NumericPath.extend _ 1 _ (n+67) _ _ (tick (fire _ _ (P.live _ _ _ _ _ _ G)))).
        eapply (IH _ _ _ (shift _ _ _ _ _ G ltac:(lia)));[lia|lia| |now rewrite T.double].
        rewrite Nat2N.inj_succ,N.pow_succ_r' in H. rewrite <-N.mul_assoc. exact H.
      + eapply NumericPath.relax;[apply (start _ _ _ _ _ _ _ G ltac:(lia) ltac:(lia) (T.exact _ _ _) Y0)|lia];lia.
  Qed.

  Theorem exact s w b a k y :
    P.active s Normal w b a k -> (-3800<=k<=3700)%Z -> V.result w b (T.real a k) y ->
    calculated s 129 (W.raw w y) 0.
  Proof.
    intros G K Y0. pose proof (P.live _ _ _ _ _ _ G) as V0.
    assert (D:a<2^64) by (rewrite <-(P.mant _ _ _ _ _ _ G);exact (Machine.bound _ (proj1 V0) A)).
    destruct (N.eq_dec a 0) as [->|L].
    - replace (T.real 0 k) with 0%R in Y0 by (unfold T.real;change (IZR (Z.of_N 0)) with 0%R;ring).
      rewrite (V.zero _ _ _ Y0).
      pose proof (C0.normalize s 0 V0 (P.mant _ _ _ _ _ _ G)) as J.
      eapply NumericPath.relax;[exact (C0.emit _ _ _ _ _ _ G ltac:(discriminate) J)|lia].
    - destruct (N.lt_ge_cases a (2^63)) as [H|H].
      + apply (exact_small 62 s w b a k);[exact G|change (Z.of_nat 62) with 62%Z;lia|lia|
          change (2^62<=a*2^62);lia|exact Y0].
      + eapply NumericPath.relax;[exact (carry _ _ _ _ _ _ _ G K ltac:(lia) (T.exact _ _ _) Y0)|lia].
  Qed.
  Theorem approx s w b a k x y :
    P.active s Normal w b a k -> (-3800<=k<=3700)%Z -> 2^61<=a ->
    T.models 2 a k x -> V.result w b x y ->
    calculated s 68 (W.raw w y) 0.
  Proof.
    intros G K L H Y0. pose proof (P.live _ _ _ _ _ _ G) as V0.
    assert (D:a<2^64) by (rewrite <-(P.mant _ _ _ _ _ _ G);exact (Machine.bound _ (proj1 V0) A)).
    destruct (N.lt_ge_cases a (2^63)) as [U0|U0].
    - destruct (N.lt_ge_cases a (2^62)) as [A0|A0].
      + apply (NumericPath.extend _ 1 _ 67 _ _ (tick (fire _ _ V0))).
        exact (start _ _ _ _ _ _ _ (shift _ _ _ _ _ G ltac:(lia))
          ltac:(lia) ltac:(lia) (T.left _ _ _ H) Y0).
      + eapply NumericPath.relax;[exact (start _ _ _ _ _ _ _ G ltac:(lia)
          ltac:(lia) (T.four _ _ _ H) Y0)|lia].
    - exact (carry _ _ _ _ _ _ _ G K ltac:(lia) (T.four _ _ _ H) Y0).
  Qed.
End Normalize.
