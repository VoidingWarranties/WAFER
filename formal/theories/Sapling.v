(* SPDX-License-Identifier: Apache-2.0 *)
(* A first-order store interface for a call-by-value evaluator. Both
   closures and programs are ordinary data. A service need only supply
   a stack of immutable binary trees. No code pointer crosses the pins. *)
From Coq Require Import List.
Import ListNotations.
Module Sapling.
  Inductive tree:= T | P (x y:tree).
  Definition car t:=match t with T=>T|P x _=>x end.
  Definition cdr t:=match t with T=>T|P _ y=>y end.
  Definition select t (x y:tree):=match t with T=>x|_=>y end.
  Definition bit b:=if b:bool then P T T else T.
  Definition tag a b c body:=P (bit a) (P (bit b) (P (bit c) body)).
  Definition env:=tag false false false T.
  Definition lit:=tag false false true.
  Definition left x:=tag false true false x.
  Definition right x:=tag false true true x.
  Definition pair x y:=tag true false false (P x y).
  Definition bind x y:=tag true false true (P x y).
  Definition app x y:=tag true true false (P x y).
  Definition test x y z:=tag true true true (P x (P y z)).
  Definition abs p:=pair (lit p) env.
  Definition pack x s:=P x s.
  Definition closure p s:=P p s.
  Inductive eval (s:tree):tree -> tree -> Prop:=
    | ask: eval s env s
    | quote x: eval s (lit x) x
    | first e x: eval s e x -> eval s (left e) (car x)
    | second e x: eval s e x -> eval s (right e) (cdr x)
    | make e f x y: eval s e x -> eval s f y -> eval s (pair e f) (P x y)
    | local e f x y: eval s e x -> eval (P x s) f y -> eval s (bind e f) y
    | call e f p u x y: eval s e (P p u) -> eval s f x ->
        eval (P x (P p u)) p y -> eval s (app e f) y
    | branch e f g x y: eval s e x -> eval s (select x f g) y -> eval s (test e f g) y.
  Lemma lambda s p:eval s (abs p) (closure p s).
  Proof. apply make;constructor. Qed.

  Definition rep (A:Type):=A->tree->Prop.
  Definition plain {A} (encode:A->tree):rep A:=fun x t=>t=encode x.
  Definition runs {A} (R:rep A) (x:A) s p:=
    exists t,eval s p t /\ R x t.
  Definition funrep {A B} (R:rep A) (S:rep B):rep (A->B):=fun f c=>
    exists p s,c=closure p s /\ forall x t,R x t -> runs S (f x) (P t c) p.
  Lemma abstraction {A B} (R:rep A) (S:rep B) f s p:
    (forall x t,R x t -> runs S (f x) (P t (closure p s)) p) ->
    runs (funrep R S) f s (abs p).
  Proof. intro H. exists (closure p s). split;[apply lambda|now exists p,s]. Qed.
  Lemma application {A B} (R:rep A) (S:rep B) f x s e g:
    runs (funrep R S) f s e -> runs R x s g -> runs S (f x) s (app e g).
  Proof.
    intros [c [E [p [u [-> H]]]]] [v [G V]].
    destruct (H _ _ V) as [w [M K]].
    exists w. split;[exact (call _ _ _ _ _ _ _ E G M)|exact K].
  Qed.
  Lemma let_in {A B} (R:rep A) (S:rep B) (f:A->B) x s e g:
    runs R x s e -> (forall v,R x v -> runs S (f x) (P v s) g) ->
    runs S (let y:=x in f y) s (bind e g).
  Proof.
    intros [v [E V]] H. destruct (H _ V) as [w [G K]].
    exists w. split;[exact (local _ _ _ _ _ E G)|exact K].
  Qed.
  Lemma computed {A} (a:A->tree) x s e:
    eval s e (a x) -> runs (plain a) x s e.
  Proof. intro H. now exists (a x). Qed.
  Lemma result {A} (a:A->tree) x s e:
    runs (plain a) x s e -> eval s e (a x).
  Proof. now intros [v [H ->]]. Qed.
End Sapling.
