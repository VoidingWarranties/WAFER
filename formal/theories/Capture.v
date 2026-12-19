(* SPDX-License-Identifier: Apache-2.0 *)
(* Iterate an arbitrary stream of pulses and high-phase data changes.
   Only the phase levels enter the operational semantics. *)
From Sable Require Export Latch.
From Coq Require Import List Bool.
Import ListNotations Switch Settled Latch.
Module Capture.
  Definition phase_run n t c d :=
    history n t (Phase c [] [] [] false) d.
  Lemma live n t c d x : exists y, phase_run n t c d x y.
  Proof. apply Latch.live. Qed.
  Inductive event := Pulse (d next:bool) | Hold (next:bool).
  Definition run n t e x y :=
    match e with
    | Pulse d h => exists z, phase_run n t false d x z /\ phase_run n t true h z y
    | Hold h => phase_run n t true h x y
    end.
  Definition update (q:bool) e := match e with Pulse d _ => d | Hold _ => q end.
  Fixpoint trace n t x es ys :=
    match es, ys with
    | [], [] => True
    | e::es,y::ys => run n t e x y /\ trace n t y es ys
    | _,_ => False
    end.
  Fixpoint values q es :=
    match es with
    | [] => []
    | e::es => update q e :: values (update q e) es
    end.
  Definition sample n t v y :=
    isolated (devices n) y /\ grounded (devices n) y (captured t v).
  Lemma exists_trace n t x es : exists ys, trace n t x es ys.
  Proof.
    revert x. induction es as [|e es IH]; intro x; [now exists []|].
    assert (step:exists y, run n t e x y).
    { destruct e as [d h|h]; [|apply live].
      destruct (live n t false d x) as [z Z]. destruct (live n t true h z) as [y Y].
      exists y,z. auto. }
    destruct step as [y Y]. destruct (IH y) as [ys T]. now exists (y::ys).
  Qed.
  Lemma signals g x fs : grounded g x fs -> agrees x fs.
  Proof. intros H i b F. exact (proj1 (H i b F)). Qed.
  Lemma part g x fs a b : grounded g x fs -> fs = a ++ b ->
    agrees x a /\ agrees x b.
  Proof. intros H E. subst fs. apply signals in H. split; intros i v I; apply H;
      apply in_or_app; auto. Qed.
  Section Certified.
    Variables (n:network) (t:storage).
    Hypothesis cert : specification n t.
    Lemma high_phase q d x y : agrees x (master t q) ->
      phase_run n t true d x y -> sample n t q y.
    Proof.
      intros X T. destruct (proj2 (cert d) q) as [_ [H _]].
      destruct (proj2 (H _ X) y T) as [S P]. split; [exact (S eq_refl)|exact P].
    Qed.
    Lemma initialize d h x y : run n t (Pulse d h) x y -> sample n t d y.
    Proof.
      intros [z [Z Y]]. apply (high_phase d h z y); [|exact Y].
      destruct (cert d) as [H _].
      assert (X:agrees x []) by (intros i v; contradiction).
      exact (signals _ _ _ (proj2 (proj2 (H _ X) z Z))).
    Qed.
    Lemma preserve q e x y :
      sample n t q x -> run n t e x y -> sample n t (update q e) y.
    Proof.
      intros [_ G]. destruct e as [d h|h].
      - intros [z [Z Y]]. apply (high_phase d h z y); [|exact Y].
        destruct (proj2 (cert d) q) as [L _].
        pose proof (proj2 (part _ _ _ (master t q) (slave t q) G eq_refl)) as P.
        pose proof (proj2 (proj2 (L x P) z Z)) as F.
        exact (proj1 (part _ _ _ (master t d) (slave t q) F eq_refl)).
      - intro Y. destruct (proj2 (cert h) q) as [_ [_ H]].
        destruct (proj2 (H x (signals _ _ _ G)) y Y) as [S P].
        split; [exact (S eq_refl)|exact P].
    Qed.
    Lemma repeat_cycles q x es ys : sample n t q x ->
      trace n t x es ys -> Forall2 (sample n t) (values q es) ys.
    Proof.
      revert q x ys. induction es as [|e es IH]; intros q x [|y ys] X T;
        try contradiction; [constructor|].
      destruct T as [Y R]. pose proof (preserve q e _ _ X Y) as S.
      constructor; [exact S|now apply (IH _ y)].
    Qed.
    Theorem sampling d h x es ys :
      trace n t x (Pulse d h :: es) ys ->
      Forall2 (sample n t) (d :: values d es) ys.
    Proof.
      destruct ys as [|y ys]; [contradiction|]. intros [A B].
      pose proof (initialize _ _ _ _ A) as Y. constructor; [exact Y|now apply (repeat_cycles _ y)].
    Qed.
  End Certified.
End Capture.
