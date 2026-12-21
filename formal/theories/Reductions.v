(* SPDX-License-Identifier: Apache-2.0 *)
(* Count actual WasmCert reductions, allowing the host state to change. *)
From WAFER Require Export Flow.
From Coq Require Import List Relation_Operators Lia.
Import ListNotations.
Module Reductions.
  Local Open Scope nat_scope.
  Section Execution.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation configuration:=(X*store*frame*Flow.expr)%type.
    Inductive count : nat -> configuration -> configuration -> Prop :=
      | zero a : count 0 a a
      | one a b : @reduce_tuple hf h a b -> count 1 a b
      | chain n k a b c : count n a b -> count k b c -> count (n+k) a c.
    Lemma correct n a b : count n a b -> @reduce_trans hf h a b.
    Proof.
      intro C. induction C;[apply rt_refl|now apply rt_step|eapply rt_trans;eassumption].
    Qed.
    Definition covers k x st es y st' ys := forall outer,
      exists n,k<=n /\ count n (x,st,outer,es) (y,st',outer,ys).
    Theorem sound k x st es y st' ys :
      covers k x st es y st' ys ->
      forall f,@reduce_trans hf h (x,st,f,es) (y,st',f,ys).
    Proof. intros C f. destruct (C f) as [n [_ P]]. exact (correct _ _ _ P). Qed.
    Lemma weaker k n x st es y st' ys :
      k<=n -> covers n x st es y st' ys -> covers k x st es y st' ys.
    Proof. intros L C f. destruct (C f) as [m [U V]]. exists m. split;[lia|exact V]. Qed.
    Lemma trans k i j x st es y st' ys z st'' zs :
      k<=i+j -> covers i x st es y st' ys -> covers j y st' ys z st'' zs ->
      covers k x st es z st'' zs.
    Proof.
      intros L A B f. destruct (A f) as [m [U V]]. destruct (B f) as [n [W Y]].
      exists (m+n). split;[lia|eapply chain;eassumption].
    Qed.
    Lemma positive x st f es st' g ys :
      Flow.plus h x st f es st' g ys ->
      exists n,0<n /\ count n (x,st,f,es) (x,st',g,ys).
    Proof.
      intro R. induction R.
      - exists 1. split;[lia|apply one;exact H].
      - destruct IHR1 as [i [A B]]. destruct IHR2 as [j [C D]].
        exists (i+j). split;[lia|eapply chain;eassumption].
    Qed.
    Lemma work x st es st' ys :
      (forall f,Flow.plus h x st f es st' f ys) -> covers 1 x st es x st' ys.
    Proof. intros R f. exact (positive _ _ _ _ _ _ _ (R f)). Qed.
    Lemma silent x st es st' ys :
      (forall f,Flow.many h x st f es st' f ys) -> covers 0 x st es x st' ys.
    Proof.
      intros R f. destruct (R f) as [[-> [_ ->]]|D].
      - exists 0. split;[lia|apply zero].
      - destruct (positive _ _ _ _ _ _ _ D) as [n [P C]]. exists n. split;[lia|exact C].
    Qed.
  End Execution.
End Reductions.
