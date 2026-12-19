(* SPDX-License-Identifier: Apache-2.0 *)
(* Mathematical interpretation of the typed operations used by the core. *)
From Sable Require Export Blast.
From Coq Require Import NArith ZArith Lia List Bool.
Import ListNotations.
Module Words.
  Local Open Scope N_scope.
  Definition modulus n := 2 ^ N.of_nat n.
  Definition white n := modulus n - 1.
  Definition clip n v := v mod modulus n.
  Definition field k n v := clip n (v / modulus k).
  Definition truth v := negb (v =? 0).
  Definition flag (b:bool) := if b then 1 else 0.
  Lemma nz n : modulus n <> 0.
  Proof. unfold modulus. apply N.pow_nonzero. lia. Qed.
  Lemma successor n : modulus (S n) = 2*modulus n.
  Proof. unfold modulus. rewrite Nat2N.inj_succ. apply N.pow_succ_r'. Qed.
  Lemma flag_bound b : flag b < 2.
  Proof. destruct b; reflexivity. Qed.
  Lemma truth_flag b : truth (flag b) = b.
  Proof. now destruct b. Qed.
  Lemma test (x:bits 1) : truth (Bits.to_N x) = Bits.single x.
  Proof. rewrite Bits.to_N_S. change (truth ((if Bits.single x then 1 else 0)+2*0) = Bits.single x).
    now destruct (Bits.single x).
  Qed.
  Lemma limb {n} (x:bits (S n)) : Bits.to_N x = 2 * Bits.to_N (vect_tl x) + flag (vect_hd x).
  Proof. rewrite Bits.to_N_S,N.add_comm. reflexivity. Qed.
  Lemma base b n : N.testbit (2*n+flag b) 0 = b.
  Proof. destruct b; unfold flag; [apply N.testbit_odd_0|rewrite N.add_0_r;apply N.testbit_even_0]. Qed.
  Lemma rest b n i : N.testbit (2*n+flag b) (N.succ i) = N.testbit n i.
  Proof.
    destruct b; unfold flag; [apply N.testbit_odd_succ|rewrite N.add_0_r;apply N.testbit_even_succ]; lia.
  Qed.
  Lemma zip (op:bool->bool->bool) (fn:N->N->N)
      (spec:forall x y i, N.testbit (fn x y) i = op (N.testbit x i) (N.testbit y i))
      (zero:op false false = false) :
    forall n (x y:bits n), Bits.to_N (vect_map2 op x y) = fn (Bits.to_N x) (Bits.to_N y).
  Proof.
    induction n as [|n IH]; intros x y; apply N.bits_inj; intro i.
    - change (N.testbit 0 i = N.testbit (fn 0 0) i).
      now rewrite spec,!N.bits_0,zero.
    - rewrite spec,!limb.
      change (vect_hd (vect_map2 op x y)) with (op (vect_hd x) (vect_hd y)).
      change (vect_tl (vect_map2 op x y)) with (vect_map2 op (vect_tl x) (vect_tl y)).
      destruct i using N.peano_ind; [now rewrite !base|].
      now rewrite !rest,IH,spec.
  Qed.
  Lemma and_ok n (x y:bits n) : Bits.to_N (Bits.and x y) = N.land (Bits.to_N x) (Bits.to_N y).
  Proof. exact (zip andb _ N.land_spec eq_refl n x y). Qed.
  Lemma or_ok n (x y:bits n) : Bits.to_N (Bits.or x y) = N.lor (Bits.to_N x) (Bits.to_N y).
  Proof. exact (zip orb _ N.lor_spec eq_refl n x y). Qed.
  Lemma xor_ok n (x y:bits n) : Bits.to_N (Bits.xor x y) = N.lxor (Bits.to_N x) (Bits.to_N y).
  Proof. exact (zip xorb _ N.lxor_spec eq_refl n x y). Qed.
  Lemma cast n m (E:n=m) (x:bits n) :
    Bits.to_N (eq_rect _ (vect bool) x _ E) = Bits.to_N x.
  Proof. destruct E. reflexivity. Qed.
  Lemma drop n off (x:bits n) :
    Bits.to_N (vect_skipn off x) = Bits.to_N x / modulus off.
  Proof.
    revert n x. induction off as [|i IH]; intros [|n] x.
    - reflexivity.
    - cbn [vect_skipn]. rewrite cast. change (modulus O) with 1. now rewrite N.div_1_r.
    - change (0 = 0 / modulus (S i)). now rewrite N.Div0.div_0_l by apply nz.
    - change (Bits.to_N (vect_skipn i (vect_tl x)) = Bits.to_N x / modulus (S i)). rewrite IH,successor,<-N.Div0.div_div.
      f_equal. apply (N.div_unique _ _ _ (flag (vect_hd x))); [apply flag_bound|apply limb].
  Qed.
  Lemma take n len (x:bits n) :
    Bits.to_N (vect_firstn len x) = clip len (Bits.to_N x).
  Proof.
    unfold clip. revert n x. induction len as [|i IH]; intros [|n] x.
    - reflexivity.
    - change (0 = Bits.to_N x mod 1). now rewrite N.mod_1_r.
    - change (0 = 0 mod modulus (S i)). now rewrite N.Div0.mod_0_l by apply nz.
    - change (Bits.to_N (vect_cons (vect_hd x) (vect_firstn i (vect_tl x))) = Bits.to_N x mod modulus (S i)). rewrite successor,limb,limb.
      change (vect_tl (vect_cons (vect_hd x) (vect_firstn i (vect_tl x))))
        with (vect_firstn i (vect_tl x)).
      change (vect_hd (vect_cons (vect_hd x) (vect_firstn i (vect_tl x)))) with (vect_hd x). rewrite IH.
      pose proof (N.mod_lt (Bits.to_N (vect_tl x)) _ (nz i)).
      pose proof (N.div_mod (Bits.to_N (vect_tl x)) _ (nz i)).
      pose proof (flag_bound (vect_hd x)).
      apply N.mod_unique with (Bits.to_N (vect_tl x)/modulus i); nia.
  Qed.
  Lemma stretch n m (x:bits (Nat.min n m)) :
    Bits.to_N (vect_extend_end_firstn x false) = Bits.to_N x.
  Proof.
    unfold vect_extend_end_firstn, vect_extend_end.
    rewrite !cast.
    change (Bits.to_N (Bits.app (Bits.zeroes (n - Nat.min n m)%nat) x) = Bits.to_N x).
    transitivity (Bits.to_N (Bits.zeroes (n - Nat.min n m)%nat) * modulus (Nat.min n m) + Bits.to_N x).
    - exact (Bits.to_N_app (Bits.zeroes (n - Nat.min n m)%nat) x).
    - rewrite Bits.to_N_zeroes. reflexivity.
  Qed.
  Theorem slice n off len (x:bits n) :
    Bits.to_N (Bits.slice off len x) = field off len (Bits.to_N x).
  Proof. unfold Bits.slice,field. now rewrite stretch,take,drop. Qed.
  Definition signed n x := Bits.to_2cZ (Bits.of_N n x).
  Definition lt n (sgn:bool) x y :=
    if sgn then Z.ltb (signed n x) (signed n y) else N.ltb x y.
  Definition compare n s c x y :=
    match c with
    | cLt => lt n s x y | cGt => lt n s y x
    | cGe => negb (lt n s x y) | cLe => negb (lt n s y x)
    end.
  Lemma less n s (x y:bits n) :
    Blast.less s x y = lt n s (Bits.to_N x) (Bits.to_N y).
  Proof. unfold lt,signed. now rewrite !Bits.of_N_to_N. Qed.
  Lemma single b : Bits.to_N (vect_cons b vect_nil) = flag b.
  Proof. now destruct b. Qed.
  Lemma compare_ok n s c (x y:bits n) :
    Bits.to_N (PrimSpecs.sigma2 (PrimTyped.Bits2 (PrimTyped.Compare s c n)) x y)
      = flag (compare n s c (Bits.to_N x) (Bits.to_N y)).
  Proof.
    rewrite Blast.comparison_ok,single.
    destruct c; cbn [compare Blast.comparison]; now rewrite less.
  Qed.
  Lemma equal_ok n (x y:bits n) :
    beq_dec x y = N.eqb (Bits.to_N x) (Bits.to_N y).
  Proof.
    unfold beq_dec. destruct (eq_dec x y) as [->|H].
    - now rewrite N.eqb_refl.
    - symmetry. apply N.eqb_neq. intro E. now apply H,Bits.to_N_inj.
  Qed.
  Lemma eq_ok n inv (x y:bits n) :
    Bits.to_N (PrimSpecs.sigma2 (PrimTyped.Bits2 (PrimTyped.EqBits n inv)) x y) =
    flag (if inv then negb (Bits.to_N x =? Bits.to_N y) else Bits.to_N x =? Bits.to_N y).
  Proof.
    rewrite <-equal_ok. destruct inv; apply single.
  Qed.
End Words.
