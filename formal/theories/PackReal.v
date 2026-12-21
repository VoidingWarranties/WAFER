(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export Nearest.
Import FloatIssue.
Module PackReal.
  Module T:=Sticky.
  Module P:=PackClock.
  Module B:=RoundBits.
  Module Q:=Nearest.
  Local Open Scope R_scope.
  Definition num w (a:W.t w):=B2R _ _ a.
  Definition finite w (a:W.t w):=is_finite _ _ a.
  Definition limit w:=T.pow (W.emax w).
  Definition gives w b z y:=
    if Rlt_bool z (limit w) then Rabs (num w y)=z /\ finite w y=true /\ W.sign w y=b
    else y=W.infinity w b.
  Definition result w b x y:=gives w b (Q.quantize w x) y.
  Definition amount w k q:=IZR q*T.pow (k-W.mw w).
  Definition valid w k q:=(P.minimum w<=k /\ 0<=q<2*W.unit w /\
    (k=P.minimum w \/ W.unit w<=q))%Z.
  Lemma weight w k : IZR (W.unit w)*T.pow (k-W.mw w)=T.pow k.
  Proof.
    unfold T.pow,W.unit. change 2%Z with (radix_val radix2).
    rewrite IZR_Zpower by (pose proof (Q.lengths w);lia). rewrite <-bpow_plus. f_equal. lia.
  Qed.
  Lemma next w k : amount w k (2*W.unit w)=amount w (k+1) (W.unit w).
  Proof.
    unfold amount. rewrite mult_IZR,Rmult_assoc,!weight. unfold T.pow.
    rewrite bpow_plus,bpow_1. change (IZR radix2) with 2. ring.
  Qed.
  Lemma below w k q : (q<2*W.unit w)%Z -> amount w k q<T.pow (k+1).
  Proof.
    intro H. replace (T.pow (k+1)) with (amount w k (2*W.unit w))
      by (rewrite next;apply weight).
    apply Rmult_lt_compat_r;[apply bpow_gt_0|now apply IZR_lt].
  Qed.
  Lemma above w k q : (W.unit w<=q)%Z -> T.pow k<=amount w k q.
  Proof.
    intro H. rewrite <-(weight w k).
    apply Rmult_le_compat_r;[apply bpow_ge_0|now apply IZR_le].
  Qed.
  Lemma ordered w k q i v :
    valid w k q -> valid w i v -> (k<i)%Z -> amount w k q<amount w i v.
  Proof.
    intros [A0 [[D M] K]] [B0 [L V]] H.
    eapply Rlt_le_trans;[exact (below w k q M)|].
    eapply Rle_trans;[|apply above;lia]. apply bpow_le. lia.
  Qed.
  Lemma unique w k q i v :
    valid w k q -> valid w i v -> amount w k q=amount w i v -> k=i /\ q=v.
  Proof.
    intros H J D. destruct (Z.lt_trichotomy k i) as [U|[->|U]].
    - pose proof (ordered _ _ _ _ _ H J U). lra.
    - split;[reflexivity|]. apply eq_IZR. apply Rmult_eq_reg_r with (T.pow (i-W.mw w));
        [exact D|pose proof (bpow_gt_0 radix2 (i-W.mw w));unfold T.pow;lra].
    - pose proof (ordered _ _ _ _ _ J H U). lra.
  Qed.
  Lemma value w y : finite w y=true ->
    exists k q, valid w k q /\ (k<=W.bias w)%Z /\
      Rabs (num w y)=amount w k q /\
      W.magnitude w y=((k-P.minimum w)*W.unit w+q)%Z.
  Proof.
    destruct y as [b|b|b p P0|b m e P0];try discriminate;intro H.
    - exists (P.minimum w),0%Z. pose proof (P.size w). split;[unfold valid;lia|].
      split;[lia|]. split.
      + change (Rabs 0=0*T.pow (P.minimum w-W.mw w)). rewrite Rabs_R0. ring.
      + change (0=(P.minimum w-P.minimum w)*W.unit w+0)%Z. ring.
    - pose proof (W.bounded w m e P0) as R0. pose proof (proj1 (Q.lengths w)) as U.
      exists (e+W.mw w)%Z,(Z.pos m).
      split;[unfold valid;lia|]. split;[unfold W.bias,W.prec in *;lia|]. split.
      + change (Rabs (F2R (Float radix2 (SpecFloat.cond_Zopp b (Z.pos m)) e))=
          IZR (Z.pos m)*T.pow (e+W.mw w-W.mw w)).
        rewrite <-F2R_Zabs. replace (e+W.mw w-W.mw w)%Z with e by lia.
        destruct b;reflexivity.
      + change ((e-W.emin w)*W.unit w+Z.pos m=(e+W.mw w-P.minimum w)*W.unit w+Z.pos m)%Z.
        rewrite U. ring.
  Qed.

  Lemma encoded w k q b y :
    valid w k (Z.of_N q) -> gives w b (amount w k (Z.of_N q)) y ->
    W.raw w y=P.encode w b k q.
  Proof.
    intros V. unfold gives. destruct (Rlt_bool_spec (amount w k (Z.of_N q)) (limit w)) as [Bound|Bound].
    - intros [D [L H]]. destruct (value _ _ L) as [i [v [J [U [F0 M]]]]].
      rewrite D in F0. destruct (unique _ _ _ _ _ V J F0) as [<- <-].
      rewrite W.word,H. unfold P.encode. rewrite P.fits by (unfold valid in V;pose proof (P.unit w);lia).
      unfold W.mag. rewrite M. reflexivity.
    - intros ->. assert (W.bias w<k)%Z.
      { destruct (Z.lt_ge_cases (W.bias w) k) as [K|K];[assumption|].
        pose proof (below w k _ (proj2 (proj1 (proj2 V)))).
        assert (T.pow (k+1)<=limit w) by (apply bpow_le;unfold W.bias in *;lia). lra. }
      apply P.large;[assumption|]. pose proof (P.unit w). pose proof (P.size w).
      unfold valid in V. lia.
  Qed.
  Lemma output w k a b y :
    P.ready w a k -> gives w b (amount w k (Z.of_N (B.rounded w a))) y ->
    W.raw w y=P.encode w b k (B.rounded w a).
  Proof.
    intros [[G X] [L R0]] D. destruct (B.total w _ L) as [_ [_ [C U]]].
    pose proof (P.unit w). pose proof (P.size w).
    destruct (N.eq_dec (B.rounded w a) (2*B.unit w)) as [O|O].
    - rewrite O,N2Z.inj_mul,P.unit in D. change (Z.of_N 2) with 2%Z in D. rewrite next in D.
      rewrite <-(P.unit w) in D.
      replace (P.encode w b k (B.rounded w a)) with (P.encode w b (k+1) (B.unit w)).
      + apply encoded;[unfold valid;lia|assumption].
      + unfold P.encode,P.digits. rewrite O,N2Z.inj_mul,P.unit. change (Z.of_N 2) with 2%Z.
        f_equal. f_equal. f_equal. ring.
    - apply encoded;[unfold valid;destruct R0;intuition lia|assumption].
  Qed.
  Theorem correct w k a b x y :
    P.ready w a k -> T.models 4 a k x -> 0<x -> result w b x y ->
    W.raw w y=P.encode w b k (B.rounded w a).
  Proof.
    intros J H D. unfold result. rewrite (Q.correct _ _ _ _ J H D). apply output. exact J.
  Qed.
  Theorem calculate s w b a k x y :
    P.active s States.Round w b a k -> P.ready w a k -> (k<=3800)%Z ->
    T.models 4 a k x -> 0<x -> result w b x y ->
    NumericPath.calculated s 3 (W.raw w y) 0.
  Proof.
    intros G P0 L H D U. rewrite (correct w k a b x y P0 H D U).
    exact (P.round _ _ _ _ _ G P0 L).
  Qed.

  Lemma tiny x k :
    0<x<IZR 4*T.delta k -> T.models 4 1 k x.
  Proof.
    intros [L H] z [j ->]. destruct (Z_le_gt_dec j 0).
    - rewrite Rcompare_Gt;[symmetry;rewrite Z.compare_gt_iff;lia|].
      assert (IZR (j*4)<=0) by (apply IZR_le;lia). pose proof (T.pos k). nra.
    - rewrite Rcompare_Lt;[symmetry;rewrite Z.compare_lt_iff;lia|].
      eapply Rlt_le_trans;[exact H|]. apply Rmult_le_compat_r;[apply bpow_ge_0|apply IZR_le;lia].
  Qed.
  Lemma under w b x y :
    0<x<IZR 4*T.delta (P.minimum w) -> result w b x y ->
    W.raw w y=W.raw w (W.zero w b).
  Proof.
    intros A0 H. assert (G:P.ready w 1 (P.minimum w)).
    { unfold P.ready. pose proof (P.size w). lia. }
    rewrite (correct _ _ _ _ _ _ G (tiny _ _ A0) (proj1 A0) H).
    rewrite W.word. destruct w;reflexivity.
  Qed.
  Lemma zero w b y :
    result w b 0 y -> W.raw w y=W.raw w (W.zero w b).
  Proof.
    unfold result,Q.quantize. rewrite round_0 by typeclasses eauto.
    change (gives w b 0 y -> W.raw w y=W.raw w (W.zero w b)).
    replace 0 with (amount w (P.minimum w) 0) at 1 by (unfold amount;ring).
    intros H. rewrite (encoded w (P.minimum w) 0 b y);[rewrite W.word;destruct w;reflexivity| |exact H].
    unfold valid. pose proof (P.size w). lia.
  Qed.
End PackReal.
