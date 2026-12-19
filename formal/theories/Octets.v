(* SPDX-License-Identifier: Apache-2.0 *)
(* Arbitrary byte streams through the data register, including unused
   high bytes and old data in a partial transfer. *)
From Sable Require Export Packet.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module Octets.
  Local Open Scope N_scope.
  Definition shifted d b := b*2^56+d/256.
  Fixpoint feed d xs :=
    match xs with [] => d | x::tl => feed (shifted d x) tl end.
  Definition radix (n:nat) := 256^N.of_nat n.
  Lemma radix_S n : radix (S n) = 256*radix n.
  Proof. unfold radix. rewrite Nat2N.inj_succ,N.pow_succ_r;auto;lia. Qed.
  Lemma pos n : radix n <> 0.
  Proof. apply N.pow_nonzero;lia. Qed.
  Lemma split d b n : (n <= 7)%nat ->
    shifted d b / radix n = b*radix (7-n) + d/radix (S n).
  Proof.
    intro L. assert (F:2^56=radix (7-n)*radix n).
    { unfold radix. rewrite <-N.pow_add_r,<-Nat2N.inj_add. rewrite Nat.sub_add by exact L. reflexivity. }
    unfold shifted. rewrite F, N.mul_assoc,N.div_add_l by apply pos.
    now rewrite N.Div0.div_div,radix_S.
  Qed.
  Lemma bound d b : d<2^64 -> b<256 -> shifted d b<2^64.
  Proof.
    intros D B. unfold shifted.
    assert (Q:d/256 < 2^56) by (apply N.Div0.div_lt_upper_bound;exact D).
    lia.
  Qed.
  Lemma fed d xs : (length xs <= 8)%nat ->
    feed d xs = Transactions.unpack xs * radix (8-length xs) + d/radix (length xs).
  Proof.
    revert d. induction xs as [|b xs IH]; intros d L.
    - cbn [feed Transactions.unpack length]. change (radix 0) with 1. now rewrite N.mul_0_l,N.add_0_l,N.div_1_r.
    - cbn [length] in *. cbn [feed Transactions.unpack].
      rewrite IH,split by lia.
      replace (8-S (length xs))%nat with (7-length xs)%nat by lia.
      replace (8-length xs)%nat with (S (7-length xs)) by lia.
      rewrite radix_S. ring.
  Qed.

  Lemma pad d xs n :
    (length xs+n=8)%nat -> d<2^64 ->
    feed d xs / radix n = Transactions.unpack xs.
  Proof.
    intros L D. rewrite fed by lia. replace (8-length xs)%nat with n by lia.
    rewrite N.div_add_l by apply pos. rewrite N.Div0.div_div.
    unfold radix. rewrite <-N.pow_add_r,<-Nat2N.inj_add,L.
    rewrite N.div_small;[apply N.add_0_r|exact D].
  Qed.
  Theorem receive d n v :
    (n<=8)%nat -> d<2^64 -> v<radix n ->
    feed d (Wire.le n v) / radix (8-n) = v.
  Proof.
    intros L D V. rewrite pad;[now apply Transactions.unpack_le|rewrite Transactions.le_length;lia|assumption].
  Qed.
  Theorem send n v :
    Transactions.unpack (Wire.le n v) = v mod radix n.
  Proof.
    revert v. induction n as [|n IH];intro v.
    - change (0 = v mod 1). now rewrite N.mod_1_r.
    - rewrite Packet.le_cons. cbn [Transactions.unpack]. now rewrite IH,radix_S,N.Div0.mod_mul_r.
  Qed.
  Lemma low v : v mod 256 < 256.
  Proof. apply N.mod_lt;lia. Qed.
  Lemma zeros d n : feed d (repeat 0 n) = d/radix n.
  Proof.
    revert d. induction n as [|n IH];intro d.
    - change (d=d/1). now rewrite N.div_1_r.
    - cbn [feed repeat]. rewrite IH. unfold shifted.
      now rewrite N.mul_0_l,N.add_0_l,N.Div0.div_div,radix_S.
  Qed.
  Lemma cat d xs ys : feed d (xs++ys) = feed (feed d xs) ys.
  Proof. revert d. induction xs;intro d;[reflexivity|apply IHxs]. Qed.
  Lemma legal_lengths s :
    Packet.formed s ->
    field 4 3 (s Header) = 0 \/ field 4 3 (s Header) = 1 \/
    field 4 3 (s Header) = 3 \/ field 4 3 (s Header) = 7.
  Proof.
    intro K. pose proof (Packet.last _ K) as E. unfold legal in E.
    rewrite !orb_true_iff,!N.eqb_eq in E. tauto.
  Qed.
End Octets.
