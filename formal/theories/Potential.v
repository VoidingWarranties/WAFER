(* SPDX-License-Identifier: Apache-2.0 *)
(* A metal shape takes the voltage of the labelled component it reaches.
   No representative selection or choice axiom is needed. This holds for
   every contact interpretation between the strict and permissive tests. *)
From Sable Require Export WireLevels.
From Coq Require Import List Bool Uint63.
Import ListNotations Contact Connectivity.
Module Potential.
  Local Open Scope uint63_scope.
  Section Metal.
    Context (s:list piece) (R:piece->piece->Prop) (v:SignalOrder.levels).
    Definition has p b:=exists q,In q s /\ terminal q<>0 /\
      path s R p q /\ v (terminal q)=b.
    Hypothesis E:equivalent s.
    Hypothesis H:interpretation R.
    Lemma total p:In p s -> exists b,has p b.
    Proof.
      intro I. destruct (proj1 (E _ H) _ I) as [q [J [K L]]].
      exists (v (terminal q)),q. exact (conj J (conj K (conj L eq_refl))).
    Qed.
    Lemma unique p b c:has p b -> has p c -> b=c.
    Proof.
      intros [q [J [K [L <-]]]] [r [U [V [W <-]]]]. apply f_equal.
      apply (proj1 (proj2 (E _ H) _ _ J U K V)).
      exact (join _ _ _ _ _ (reverse _ _ _ _ L) W).
    Qed.
    Lemma same p q b:path s R p q -> has p b -> has q b.
    Proof.
      intros A [x [I [N [P T]]]]. exists x.
      exact (conj I (conj N (conj (join _ _ _ _ _ (reverse _ _ _ _ A) P) T))).
    Qed.
    Lemma label p:In p s -> terminal p<>0 -> has p (v (terminal p)).
    Proof.
      intros I N. exists p. split;[exact I|]. split;[exact N|]. split;[|reflexivity].
      exact (proj2 (proj2 (E _ H) _ _ I I N N) eq_refl).
    Qed.
    Lemma wire t p i:RouteSeal.directory t -> (i <? 120000)=true ->
      In p s -> terminal p=NetNames.wire t i -> has p (WireLevels.read t v i).
    Proof.
      intros D L I T. unfold WireLevels.read. rewrite <- T. apply label;[exact I|].
      rewrite T. exact (WireLevels.live _ _ D L).
    Qed.
  End Metal.
End Potential.
