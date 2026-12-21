(* SPDX-License-Identifier: Apache-2.0 *)
(* Curried recursion decreasing on a later argument. All the
   well-foundedness proofs remain in the generated Rocq terms. *)
From WAFER Require Export Vine.
Module VineFix.
  Import Sapling Vine.
  Definition more p x s:=P x (P p s).
  Definition two p x y s:=more p y (more (abs p) x s).
  Definition three p x y z s:=more p z (two (abs p) x y s).
  Lemma curry2 {A B C} {a:A->tree} {b:B->tree} {R:rep C} {f s p}:
    (forall x y,runs R (f x y) (two p (a x) (b y) s) p) ->
    runs (funrep (plain a) (funrep (plain b) R)) f s (abs (abs p)).
  Proof. intro H. apply lam_data;intro. now apply lam_data. Qed.
  Lemma curry_fn {A B C} {R:rep A} {b:B->tree} {S:rep C} {f s p}:
    (forall x t,R x t -> forall y,runs S (f x y) (two p t (b y) s) p) ->
    runs (funrep R (funrep (plain b) S)) f s (abs (abs p)).
  Proof. intro H. apply lam;intros. apply lam_data. now apply H. Qed.
  Lemma curry3 {A B C D} {a:A->tree} {b:B->tree} {c:C->tree} {R:rep D} {f s p}:
    (forall x y z,runs R (f x y z) (three p (a x) (b y) (c z) s) p) ->
    runs (funrep (plain a) (funrep (plain b) (funrep (plain c) R))) f s (abs (abs (abs p))).
  Proof. intro H. apply lam_data;intro. apply lam_data;intro. now apply lam_data. Qed.
  Lemma push {s e f x p u} (F:eval s e (P (abs p) u)) (X:eval s f x):
    eval s (app e f) (P p (more (abs p) x u)).
  Proof. exact (Sapling.call _ _ _ _ _ _ _ F X (lambda _ _)). Qed.
  Lemma rec2 {A B C} {a:A->tree} {b:B->tree} {R:rep C} {x y z s e f g p u}
    (E:eval s e (P (abs p) u)) (X:runs (plain a) x s f) (Y:runs (plain b) y s g)
    (H:runs R z (two p (a x) (b y) u) p):
    runs R z s (app (app e f) g).
  Proof. exact (rec1 (push E (result _ _ _ _ X)) Y H). Qed.
  Lemma rec_fn {A B C} {R:rep A} {b:B->tree} {S:rep C} {x y z s e f g p u}
    (E:eval s e (P (abs p) u)) (X:runs R x s f) (Y:runs (plain b) y s g)
    (H:forall t,R x t -> runs S z (two p t (b y) u) p):
    runs S z s (app (app e f) g).
  Proof.
    destruct X as [t [V W]]. exact (rec1 (push E V) Y (H t W)).
  Qed.
  Lemma rec3 {A B C D} {a:A->tree} {b:B->tree} {c:C->tree} {R:rep D}
    {x y z w s e f g h p u}
    (E:eval s e (P (abs (abs p)) u))
    (X:runs (plain a) x s f) (Y:runs (plain b) y s g) (Z:runs (plain c) z s h)
    (H:runs R w (three p (a x) (b y) (c z) u) p):
    runs R w s (app (app (app e f) g) h).
  Proof. exact (rec2 (push E (result _ _ _ _ X)) Y Z H). Qed.
End VineFix.
