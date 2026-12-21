(* SPDX-License-Identifier: Apache-2.0 *)
(* The proof generator composes these lemmas. Values and the functions
   they implement are indices. The Rocq conversion check against the
   original definitions is independent of the generator. *)
From WAFER Require Export Sapling.
Module Vine.
  Import Sapling.
  Lemma lit_at {A} (a:A->tree) (x:A) s:runs (plain a) x s (lit (a x)).
  Proof. now apply computed,quote. Qed.
  Lemma read {A} (a:A->tree) (x:A) {s p} (E:eval s p (a x)):
    runs (plain a) x s p.
  Proof. now apply computed. Qed.
  Lemma get {A} {R:rep A} {x s p t} (K:R x t) (H:eval s p t):runs R x s p.
  Proof. now exists t. Qed.
  Lemma lam {A} (R:rep A) (s p:tree) {B} {S:rep B} {f}
    (H:forall x t,R x t -> runs S (f x) (P t (P p s)) p):
    runs (funrep R S) f s (abs p).
  Proof. now apply abstraction. Qed.
  Lemma lam_data {A} (a:A->tree) (s p:tree) {B} {S:rep B} {f}
    (H:forall x,runs S (f x) (P (a x) (P p s)) p):
    runs (funrep (plain a) S) f s (abs p).
  Proof. apply abstraction. now intros x t ->. Qed.
  Lemma use {A B} {R:rep A} {S:rep B} {f x s e g}
    (F:runs (funrep R S) f s e) (X:runs R x s g):
    runs S (f x) s (app e g).
  Proof. exact (application _ _ _ _ _ _ _ F X). Qed.
  Lemma letop {A B} {R:rep A} {S:rep B} {x y s e g}
    (E:runs R x s e) (H:forall t,R x t -> runs S y (P t s) g):
    runs S y s (bind e g).
  Proof.
    destruct E as [t [X T]]. destruct (H t T) as [w [G V]].
    exists w. split;[exact (local _ _ _ _ _ X G)|exact V].
  Qed.
  Lemma rec1 {A B} {a:A->tree} {R:rep B} {x y s e f p u}
    (E:eval s e (P p u)) (X:runs (plain a) x s f)
    (H:runs R y (P (a x) (P p u)) p):
    runs R y s (app e f).
  Proof.
    destruct H as [t [M V]]. exists t. split;[|exact V].
    exact (call _ _ _ _ _ _ _ E (result _ _ _ _ X) M).
  Qed.
  Lemma emit {s t e f x} (E:eval s e x) (K:eval (P x s) f t):eval s (bind e f) t.
  Proof. now apply (local _ _ _ x). Qed.
  Lemma cause {A} {R:rep A} {v s p q g} {x}
    (E:eval s p x) (W:runs R v s (select x q g)):
    runs R v s (test p q g).
  Proof.
    destruct W as [t [G H]]. exists t. split;[exact (branch _ _ _ _ _ _ E G)|exact H].
  Qed.
  Lemma store {A} {R:rep A} {v s p q x}
    (E:eval s p x) (W:runs R v (P x s) q):
    runs R v s (bind p q).
  Proof.
    destruct W as [t [G H]]. exists t. split;[exact (local _ _ _ _ _ E G)|exact H].
  Qed.
  Lemma transport {A B} (a:rep A) (b:rep B) (f g:A->B) s p:
    (forall x,f x=g x) ->
    runs (funrep a b) f s p -> runs (funrep a b) g s p.
  Proof.
    intros H [v [E [k [u [J Y]]]]]. exists v. split;[exact E|].
    exists k,u. split;[exact J|]. intros x t F. rewrite <-H. now apply Y.
  Qed.
  Lemma transport2 {A B C} (a:rep A) (b:rep B) (c:rep C) (f g:A->B->C) s p:
    (forall x y,f x y=g x y) ->
    runs (funrep a (funrep b c)) f s p -> runs (funrep a (funrep b c)) g s p.
  Proof.
    intros H [v [E [k [u [J Y]]]]]. exists v. split;[exact E|].
    exists k,u. split;[exact J|]. intros x t F.
    exact (transport _ _ _ _ _ _ (H x) (Y _ _ F)).
  Qed.
End Vine.
