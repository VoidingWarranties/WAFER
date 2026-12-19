(* SPDX-License-Identifier: Apache-2.0 *)
(* A bit-level view of the variable shifts. Coordinates are Z to
   coincide with CompCert's testbit interface. *)
From Sable Require Export WasmWord Stages.
From Coq Require Import NArith ZArith Bool Lia.
Import Mirror Words.
Module PermutationBits.
  Local Open Scope Z_scope.
  Module W:=WasmWord.
  Inductive kind := Shl | ShrS | ShrU | RotL | RotR.
  Definition width w := Z.of_N (W.width w).
  Definition view a := Z.testbit (Z.of_N a).
  Definition agree m (u v:Z->bool) := forall i, 0<=i<m -> u i=v i.
  Definition pick m k n (f:Z->bool) i :=
    match k with
    | Shl=>if i <? n then false else f (i-n)
    | ShrS=>f (Z.min (i+n) (m-1))
    | ShrU=>if i+n <? m then f (i+n) else false
    | RotL=>f ((i-n) mod m)
    | RotR=>f ((i+n) mod m) end.
  Definition l_in m k (f:Z->bool) := match k with RotL=>f (m-1)|_=>false end.
  Definition r_in m k (f:Z->bool) :=
    match k with ShrS=>f (m-1)|RotR=>f 0|_=>false end.
  Definition left k := match k with Shl|RotL=>true|_=>false end.
  Definition turn m k (f:Z->bool) i :=
    if left k then if i =? 0 then l_in m k f else f (i-1)
    else if i =? m-1 then r_in m k f else f (i+1).

  Lemma zero m k f : agree m f (pick m k 0 f).
  Proof.
    intros i I. destruct k;cbn [pick].
    - destruct (Z.ltb_spec i 0);[lia|]. now rewrite Z.sub_0_r.
    - replace (Z.min (i+0) (m-1)) with i by lia. reflexivity.
    - rewrite Z.add_0_r. destruct (Z.ltb_spec i m);[reflexivity|lia].
    - now rewrite Z.sub_0_r,Z.mod_small by lia.
    - now rewrite Z.add_0_r,Z.mod_small by lia.
  Qed.
  Lemma compose m k n f g :
    0<=n -> agree m g (pick m k n f) ->
    agree m (turn m k g) (pick m k (n+1) f).
  Proof.
    intros N P i I. destruct k;cbn [turn left r_in l_in pick].
    - destruct (Z.eqb_spec i 0).
      + destruct (Z.ltb_spec i (n+1));[reflexivity|lia].
      + rewrite P by lia. cbn [pick].
        destruct (Z.ltb_spec (i-1) n),(Z.ltb_spec i (n+1));try lia;try reflexivity.
        f_equal;lia.
    - destruct (Z.eqb_spec i (m-1));rewrite P by lia;cbn [pick];f_equal;lia.
    - destruct (Z.eqb_spec i (m-1)).
      + destruct (Z.ltb_spec (i+(n+1)) m);[lia|reflexivity].
      + rewrite P by lia. cbn [pick]. replace (i+1+n) with (i+(n+1)) by lia. reflexivity.
    - destruct (Z.eqb_spec i 0);rewrite P by lia;cbn [pick];f_equal.
      + subst i. replace (m-1-n) with (0-(n+1)+1*m) by lia. now rewrite Z_mod_plus_full.
      + f_equal;lia.
    - destruct (Z.eqb_spec i (m-1));rewrite P by lia;cbn [pick];f_equal.
      + subst i. replace (m-1+(n+1)) with (0+n+1*m) by lia. now rewrite Z_mod_plus_full.
      + f_equal;lia.
  Qed.

  Lemma positive w : 1<width w<=64.
  Proof. destruct w;[change (1<64<=64)|change (1<32<=64)];lia. Qed.
  Lemma power w : Z.of_N (W.modulus w)=2^width w.
  Proof. destruct w;reflexivity. Qed.
  Lemma equal w x y : (y<W.modulus w)%N -> agree (width w) (view x) (view y) ->
    (x mod W.modulus w)%N=y.
  Proof.
    intros B E. apply N2Z.inj. rewrite N2Z.inj_mod,power.
    assert (K:Z.of_N y mod 2^width w=Z.of_N y).
    { rewrite <-power. apply Z.mod_small. lia. }
    apply Z.bits_inj. intro i. pose proof (positive w).
    destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
    destruct (Z_lt_ge_dec i (width w)).
    - rewrite Z.mod_pow2_bits_low by lia. exact (E i ltac:(lia)).
    - rewrite <-K. now rewrite !Z.mod_pow2_bits_high by lia.
  Qed.
  Lemma flag_value b : Z.of_N (flag b)=Z.b2z b.
  Proof. destruct b;reflexivity. Qed.
  Lemma head w a :
    NumWords.sign w a=flag (view a (width w-1)).
  Proof.
    assert (E:Z.of_N (NumWords.sign w a)=
      (Z.of_N a/2^(width w-1)) mod 2).
    { destruct w;cbn [NumWords.sign];unfold field,clip;
       rewrite N2Z.inj_mod,N2Z.inj_div;reflexivity. }
    apply N2Z.inj. rewrite E,flag_value. unfold view.
    now rewrite Z.testbit_spec' by (pose proof (positive w);lia).
  Qed.
  Lemma tail a : field 0 1 a=flag (view a 0).
  Proof.
    rewrite NumWords.low. apply N2Z.inj. unfold clip,view.
    rewrite N2Z.inj_mod,flag_value,Z.testbit_spec' by lia.
    now rewrite Z.pow_0_r,Z.div_1_r.
  Qed.
  Definition push_left (a:N) b := (field 0 63 a*2+flag b)%N.
  Definition push_right w (a:N) b := (flag b*W.half w+(a/2) mod W.half w)%N.
  Lemma shift_left a b i : 0<=i<64 ->
    view (push_left a b) i=if i =? 0 then b else view a (i-1).
  Proof.
    intro I. unfold view,push_left.
    rewrite NumWords.low,N.mul_comm,N2Z.inj_add,N2Z.inj_mul,flag_value.
    change (Z.of_N 2) with 2.
    destruct (Z.eqb_spec i 0).
    - subst i. now rewrite Z.testbit_0_r.
    - unfold clip. rewrite N2Z.inj_mod.
      replace i with (Z.succ (i-1)) at 1 by lia.
      rewrite Z.testbit_succ_r by lia. change (Z.of_N (modulus 63)) with (2^63).
      now rewrite Z.mod_pow2_bits_low by lia.
  Qed.
  Lemma shift_right w a b i : 0<=i<width w ->
    view (push_right w a b) i=if i =? width w-1 then b else view a (i+1).
  Proof.
    intro I. unfold view,push_right. rewrite N2Z.inj_add,N2Z.inj_mul,flag_value,
      N2Z.inj_mod,N2Z.inj_div.
    replace (Z.of_N (W.half w)) with (2^(width w-1)) by (destruct w;reflexivity).
    change (Z.of_N 2) with (2^1). destruct (Z.eqb_spec i (width w-1)).
    - subst i. apply Z.testbit_unique with ((Z.of_N a/2^1) mod 2^(width w-1)) 0.
      + apply Z.mod_pos_bound. apply Z.pow_pos_nonneg;lia.
      + ring.
    - rewrite <-Z.mod_pow2_bits_low with (n:=width w-1) by lia.
      rewrite (Z.add_comm (_ * _)),Z_mod_plus_full,Z.mod_mod by (apply Z.pow_nonzero;lia).
      rewrite Z.mod_pow2_bits_low,Z.div_pow2_bits;lia || reflexivity.
  Qed.

  Definition slide w k a :=
    if left k then push_left a (l_in (width w) k (view a))
    else push_right w a (r_in (width w) k (view a)).
  Lemma cycle w k n f a : 0<=n -> agree (width w) (view a) (pick (width w) k n f) ->
    agree (width w) (view (slide w k a)) (pick (width w) k (n+1) f).
  Proof.
    intros N P i I. rewrite <-(compose _ _ _ _ _ N P i I).
    unfold slide,turn. destruct (left k).
    - apply shift_left. pose proof (positive w);lia.
    - now apply shift_right.
  Qed.
End PermutationBits.
