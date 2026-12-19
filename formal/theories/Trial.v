(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia.
From Sable Require Export Residual UnpackPair.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
(* One restoring digit, shared by quotient and square root. *)
Module Trial.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition take x y:=flag (y<=?x).
  Definition rem x y:=x-take x y*y.
  Definition digit x y c:=c*2+take x y.
  Lemma split_rem x y : x=take x y*y+rem x y.
  Proof. unfold rem,take. destruct (N.leb_spec y x);cbn [flag];lia. Qed.
  Lemma lt x y : x<2*y -> rem x y<y.
  Proof. unfold rem,take. destruct (N.leb_spec y x);cbn [flag];lia. Qed.
  Lemma small x y c : digit x y c<2*(c+1).
  Proof. unfold digit,take. pose proof (flag_bound (y<=?x)). lia. Qed.
  Lemma step_digit x y c :
    2*c*y+x=digit x y c*y+rem x y.
  Proof. unfold digit. pose proof (split_rem x y). nia. Qed.
  Record signals s x y:Prop:={
    backing:backed s;
    partial:compute U.partial s pins=x;
    term:compute U.term s pins=y;
    subtract:truth (compute U.do_sub s pins)=true
  }.
  Lemma quotient s : running s Quotient -> signals s (s A) (s B).
  Proof. intro G. constructor;[exact (proj1 G)|..];rewrite (Carry.at_mode _ _ G);reflexivity. Qed.
  Lemma total s x y : signals s x y ->
    compute U.total s pins=Carry.wide x y true.
  Proof. intros [B0 H D J]. now rewrite (Carry.total _ B0),H,D,J. Qed.
  Lemma carry s x y : signals s x y -> compute U.carry s pins=take x y.
  Proof.
    intro G. pose proof (NumWords.bound _ U.term s (backing _ _ _ G)) as B0.
    rewrite (term _ _ _ G) in B0.
    rewrite (Carry.bit _ (backing _ _ _ G)),(total _ _ _ G).
    unfold take. f_equal. exact (Carry.borrow _ _ B0).
  Qed.
  Lemma remainder s x y : signals s x y -> compute U.remainder s pins=rem x y.
  Proof.
    intro G. pose proof (NumWords.bound _ U.partial _ (backing _ _ _ G)) as B0.
    rewrite (partial _ _ _ G) in B0. change (x<2^64) in B0.
    unfold U.remainder. rewrite Addresses.mux_run,(carry _ _ _ G),Carry.sum,(total _ _ _ G).
       unfold rem,take,Carry.wide. rewrite truth_flag.
    destruct (N.leb_spec y x);cbn [flag];[symmetry;apply N.mod_unique with 1;lia|rewrite N.mul_0_l,N.sub_0_r;exact (partial _ _ _ G)].
  Qed.
  Lemma append s x y : signals s x y -> s C<2^63 ->
    compute U.digit s pins=digit x y (s C).
  Proof.
    intros G L. change (field 0 63 (s C)*2+compute U.carry s pins=digit x y (s C)).
    rewrite low,(carry _ _ _ G). unfold clip. rewrite N.mod_small by exact L. reflexivity.
  Qed.
  Lemma bounded n q : q*2^n<2^62 -> q<2^62.
  Proof.
    intro H. pose proof (N.pow_nonzero 2 n ltac:(lia)). nia.
  Qed.
  Lemma next n x y q : q*2^(N.succ n)<2^62 -> (n<62) ->
    digit x y q*2^n<2^62.
  Proof.
    intros A0 D. rewrite N.pow_succ_r' in A0.
    assert (K:2^62=2^(62-n)*2^n) by (rewrite <-N.pow_add_r;f_equal;lia).
    assert (P:0<2^n) by (pose proof (N.pow_nonzero 2 n ltac:(lia));lia).
    assert (V:q*2<2^(62-n)) by (apply (proj2 (N.mul_lt_mono_pos_r _ _ _ P));rewrite <-K,<-N.mul_assoc;assumption).
    replace (62-n) with (N.succ (61-n)) in V by lia.
    rewrite N.pow_succ_r' in V.
    pose proof (small x y q). rewrite K. replace (62-n) with (N.succ (61-n)) by lia.
    rewrite N.pow_succ_r'. apply (proj1 (N.mul_lt_mono_pos_r _ _ _ P));lia.
  Qed.
End Trial.
