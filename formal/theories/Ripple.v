(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import NArith Lia Bool.
Module Ripple.
  Local Open Scope N_scope.
  Definition cell := bool -> bool -> bool -> bool * bool.
  Definition preserves (gate : cell) :=
    forall a b c, let '(s,k) := gate a b c in
      N.b2n s + 2 * N.b2n k = N.b2n a + N.b2n b + N.b2n c.

  Fixpoint chain (gate : cell) (width : nat) (x y : N) (cin : bool) : N :=
    match width with
    | O => N.b2n cin
    | S n => let '(s,k) := gate (N.odd x) (N.odd y) cin in
             N.b2n s + 2 * chain gate n (N.div2 x) (N.div2 y) k
    end.

  Definition modulus (width : nat) := 2 ^ N.of_nat width.
  Lemma step n : modulus (S n) = 2 * modulus n.
  Proof. unfold modulus. rewrite Nat2N.inj_succ, N.pow_succ_r; lia. Qed.

  Theorem sum gate : preserves gate ->
    forall width x y cin,
    x < modulus width -> y < modulus width ->
    chain gate width x y cin = x + y + N.b2n cin.
  Proof.
    intros ok width. induction width as [|n IH]; intros x y cin Hx Hy.
    - change (x < 1) in Hx. change (y < 1) in Hy. cbn [chain]. lia.
    - rewrite step in Hx, Hy. cbn [chain].
      specialize (ok (N.odd x) (N.odd y) cin).
      destruct (gate (N.odd x) (N.odd y) cin) as [s k].
      pose proof (N.div2_odd x). pose proof (N.div2_odd y).
      rewrite IH; lia.
  Qed.

  Definition addsub (gate : cell) (width : nat) x y (sub : bool) :=
    chain gate width x (if sub then modulus width - 1 - y else y) sub.

  Theorem addsub64 gate : preserves gate ->
    forall x y sub, x < 2^64 -> y < 2^64 ->
    addsub gate 64 x y sub = if sub then 2^64 + x - y else x + y.
  Proof.
    intros ok x y [] Hx Hy; unfold addsub;
      rewrite (sum gate ok); try change (modulus 64) with (2^64) in *;
      cbn [N.b2n]; lia.
  Qed.

  Theorem no_borrow gate : preserves gate ->
    forall x y, x < 2^64 -> y < 2^64 ->
    (2^64 <= addsub gate 64 x y true <-> y <= x).
  Proof. intros H x y X Y. rewrite (addsub64 gate H x y true X Y). lia. Qed.
End Ripple.
