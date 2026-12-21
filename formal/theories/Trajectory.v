(* SPDX-License-Identifier: Apache-2.0 *)
(* Constructive non-vacuity. Every charge assignment has a trajectory,
   even when a rail is shorted. The safety proofs exclude contention at
   the specified samples. *)
From WAFER Require Export Switch.
From Coq Require Import List Bool Lia PeanoNat Compare_dec.
Import ListNotations Switch.

Module Trajectory.
  Lemma failed {A} (f:A -> bool) l :
    forallb f l = false -> exists x, In x l /\ f x = false.
  Proof.
    induction l as [|x l IH]; [discriminate|].
    cbn [forallb]. rewrite andb_false_iff. intros [E|E].
    - exists x. auto using in_eq.
    - destruct (IH E) as [j [J F]]. exists j. auto using in_cons.
  Qed.
  Section Reach.
    Variables (g:graph) (x:charge) (p:bool).
    Definition domain := rail p :: flat_map (fun d => [a d;b d]) g.
    Lemma endpoint d : In d g -> In (a d) domain /\ In (b d) domain.
    Proof. intro I. split; right; apply in_flat_map; exists d; simpl; auto. Qed.
    Lemma extend l :
      (forall j, In j l -> path g x p j) ->
      closed g p (active x) l = false ->
      exists j, ~ In j l /\ In j domain /\ path g x p j.
    Proof.
      intros H C. apply failed in C as [d [I F]].
      destruct (endpoint _ I) as [U V].
      apply orb_false_iff in F as [X F]. apply negb_false_iff in X.
      unfold joined in F. rewrite andb_false_iff,!orb_false_iff,!negb_false_iff in F.
      destruct F as [[A B]|[A B]]; apply reached in A as [D N];
        apply not_true_iff_false in B; rewrite mem_ok in B.
      - exists (b d). repeat split; auto. apply (forward _ _ _ d); auto.
      - exists (a d). repeat split; auto. apply (reverse _ _ _ d); auto.
    Qed.
    Lemma exact_set : exists l, forall i, In i l <-> path g x p i.
    Proof.
      assert (H:forall n l, length domain < n + length l ->
                         NoDup l -> incl l domain -> In (rail p) l ->
                         (forall i, In i l -> path g x p i) ->
                         exists r, forall i, In i r <-> path g x p i).
      { induction n as [|n IH]; intros l L D I A P.
        - pose proof (NoDup_incl_length D I). lia.
        - destruct (closed g p (active x) l) eqn:C.
          + exists l. intro i. split; [exact (P i)|].
            intro H. apply mem_ok. exact (region g p _ l A x (fun _ E => E) _ C H).
          + destruct (extend l P C) as [j [J [B E]]].
            apply (IH (j::l)); [change (length domain < n + S (length l)); lia|now constructor| |now right|].
            * intros i [<-|K];auto.
            * intros i [<-|K];auto. }
      apply (H (length domain) [rail p]); [change (length domain < length domain + 1); lia| | |now left|].
      - constructor; [apply in_nil|constructor].
      - intros i [<-|[]]. now left.
      - intros i [<-|[]]. constructor.
    Qed.
  End Reach.
  Lemma moves net m x : exists y, round net m x y.
  Proof.
    destruct (exact_set (devices net) x true) as [hi H].
    destruct (exact_set (devices net) x false) as [lo L].
    exists (fun i => if enabled net m i then
                     if mem i hi then true else if mem i lo then false else x i
                     else x i).
    unfold round. intro i. destruct (enabled net m i); [|reflexivity].
    split.
    - intros [|] [D N]; cbn [negb] in N.
      + assert (A:mem i hi = true) by now rewrite mem_ok,H. now rewrite A.
      + assert (A:mem i hi = false) by now rewrite <- not_true_iff_false,mem_ok,H.
        assert (B:mem i lo = true) by now rewrite mem_ok,L. now rewrite A,B.
    - intro F. destruct (mem i hi) eqn:A.
      + rewrite mem_ok,H in A. now destruct (F _ A).
      + destruct (mem i lo) eqn:B; [|reflexivity]. rewrite mem_ok,L in B.
        now destruct (F _ B).
  Qed.
  Theorem total net m k x : exists y, ticks net m k x y.
  Proof.
    revert x. induction k; intro x; [exists x; constructor|].
    destruct (moves net m x) as [y Y]. destruct (IHk y) as [z Z].
    exists z. now apply (advance _ _ _ _ y).
  Qed.
  Lemma trans net m n k x y z :
    ticks net m n x y -> ticks net m k y z -> ticks net m (n+k) x z.
  Proof.
    intros H J. induction H; [exact J|]. cbn. econstructor; eauto.
  Qed.
  Lemma split net m n k x z : ticks net m (n+k) x z ->
    exists y, ticks net m n x y /\ ticks net m k y z.
  Proof.
    revert x. induction n; intros x X.
    - exists x. split; [constructor|exact X].
    - cbn in X. inversion X as [|? ? u ? R U]; subst. specialize (IHn _ U).
      destruct IHn as [t [T Z]]. exists t. split; [econstructor; eauto|exact Z].
  Qed.
End Trajectory.
