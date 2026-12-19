(* SPDX-License-Identifier: Apache-2.0 *)
(* At each clock the low part of C holds the quotient prefix. The
   rest of C is the as-yet unread suffix of x. Separate the arithmetic
   invariant from the simultaneous register updates. *)
From Sable Require Export WasmWord.
From Coq Require Import NArith Lia.
Import Mirror Words.
Module LongDivision.
  Local Open Scope N_scope.
  Definition inv w x d m a c :=
    exists h u q,
      WasmWord.modulus w=m*h /\ u<m /\ q<h /\ a<d /\
      x=(d*q+a)*m+u /\ c mod WasmWord.modulus w=u*h+q.
  Definition high w c := WasmWord.half w <=? c mod WasmWord.modulus w.
  Definition part w a c := a*2+flag (high w c).
  Definition ge w d a c := d <=? part w a c.
  Definition rem w d a c := part w a c - (if ge w d a c then d else 0).
  Definition digit w d a c := c*2+flag (ge w d a c).
  Lemma start w x d c :
    x<WasmWord.modulus w -> 0<d -> c mod WasmWord.modulus w=x ->
    inv w x d (WasmWord.modulus w) 0 c.
  Proof. intros. exists 1,x,0. rewrite !N.mul_0_r,!N.mul_1_r. repeat split;lia. Qed.
  Lemma complete w x d a c : inv w x d 1 a c ->
    a=x mod d /\ c mod WasmWord.modulus w=x/d.
  Proof.
    intros [h [u [q [M [U [Q [R [X Y]]]]]]]].
    assert (u=0) by lia. subst u. rewrite N.mul_1_r,N.add_0_r in X.
    split;[apply N.mod_unique with q|rewrite Y,N.mul_0_l,N.add_0_l;apply N.div_unique with a];auto.
  Qed.
  Lemma small w x d m a c :
    x<WasmWord.modulus w -> inv w x d (2*m) a c -> a<2^63.
  Proof.
    intros B [h [u [q [M [U [Q [R [X Y]]]]]]]].
    pose proof (WasmWord.capped w). nia.
  Qed.
  Lemma split_digit h u q m :
    u<2*m -> q<h ->
    let b:=m*h<=?u*h+q in
    exists v, v<m /\ u=flag b*m+v.
  Proof.
    intros U Q. cbn zeta. destruct (N.leb_spec (m*h) (u*h+q));unfold flag.
    - exists (u-m). split;nia.
    - exists u. split;nia.
  Qed.

  Lemma next w x d m a c c' :
    inv w x d (2*m) a c ->
    c' mod WasmWord.modulus w=digit w d a c mod WasmWord.modulus w ->
    inv w x d m (rem w d a c) c'.
  Proof.
    intros [h [u [q [M [U [Q [R [X Y]]]]]]]] E.
    assert (H:WasmWord.half w=m*h) by (rewrite WasmWord.twice in M;nia).
    assert (K:exists v, v<m /\ u=flag (high w c)*m+v).
    { unfold high. rewrite Y,H. exact (split_digit _ _ _ _ U Q). }
    destruct K as [v [V S]].
    pose proof (N.div_mod c (WasmWord.modulus w) ltac:(pose proof (WasmWord.pos w);lia)) as T.
    set (k:=c/WasmWord.modulus w) in *. rewrite Y in T.
    exists (2*h),v,(2*q+flag (ge w d a c)).
    split;[nia|]. split;[exact V|].
    assert (A:flag (ge w d a c)<2) by (destruct (ge w d a c);unfold flag;lia).
    split;[lia|]. split.
    - unfold rem,ge,part. destruct (N.leb_spec d (a*2+flag (high w c)));destruct (high w c);unfold flag in *;lia.
    - split.
      + assert (P:part w a c=d*flag (ge w d a c)+rem w d a c).
        { unfold rem,ge. destruct (N.leb_spec d (part w a c));unfold flag;lia. }
        rewrite X,S. replace (d*(2*q+flag (ge w d a c))+rem w d a c) with
          (2*d*q+(d*flag (ge w d a c)+rem w d a c)) by ring.
        rewrite <-P. unfold part. ring.
      + rewrite E. symmetry. apply N.mod_unique with (2*k+flag (high w c)).
        * rewrite M. clear -V A Q. nia.
        * unfold digit. rewrite (T : c=_ ) at 1. rewrite S,M. ring.
  Qed.
End LongDivision.
