(* SPDX-License-Identifier: Apache-2.0 *)
(* Keep both circuit states from the cold sample through the last
   loader edge and the command that seals the private storage bank. *)
From WAFER Require Export TreeTerminal TreeBench.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeHandoff.
  Import TreeBench.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.restore TreeGuardRun.output
    TreeTerminal.connected TreeInit.start Sequential.tick Sequential.stream TreeBoard.observed.
  Definition ended s ps u:=State (fold_left tick ps (chip (armed s))) u.
  Definition unsealed v g:=
    held v (Admit (TreeGuardEnd.starts (HostModule.file g))) /\
    TreeGuardPhase.clean (board (approved v (HostModule.file g)))
      (TreeGuardEnd.begin_at (HostModule.file g)).
  Definition locked v:=held v Deny /\
    TreeGuardPhase.clean (board (refused v)) Handoff.Aborted /\ published (refused v) false.
  Lemma accept u b:TreeGuardLink.committed Handoff.Boot (board u) 0 -> unsealed u b.
  Proof.
    intros [D _]. destruct (allowed u (HostModule.file b)) as [L [I [K W]]].
    pose proof (TreeGuardPhase.prepare _ _ D L I) as X. now rewrite K,W in X.
  Qed.
  Lemma deny u c:TreeGuardLink.committed Handoff.Boot (board u) c -> locked u.
  Proof.
    intro E. destruct (TreeGuardEnd.reject _ _ (pins u Deny) E eq_refl eq_refl eq_refl)
      as [F K]. split;[exact F|]. split;[exact K|].
    intros p W. exact (TreeGuardSession.published _ false p K W).
  Qed.
  Section Install.
    Context (gc:TreeArena.policy) (cap:N) (xs:list N) (n:N) (ys:list N).
    Local Notation observe:=(TreeBoard.observed xs n ys).
    Local Notation decision:=(TreeStage.decision xs n ys).
    Local Notation fits:=(TreeTerminal.fits gc cap xs n ys).
    Definition wire s es:=TreeTerminal.connected gc cap xs n ys (board (armed s)) (chip (stage s)) es.
    Definition bounded es:=Forall TreeGuardStore.bounded es.
    Definition result u m c:=
      match observe m c with
      | TreeStage.Admit g=>c=0 /\ TreeStage.grant_evidence xs n ys g /\ unsealed u g
      | TreeStage.Fault=>c=10 /\ (exists q,TreeQuota.denied gc cap m q) /\ locked u
      | v=>c=0 /\ decision v /\ locked u end.
    Hypothesis R:TreeArena.relates (TreeInit.start xs n ys) (TreeImage.initial xs n ys).
    Lemma start s:TreeGuardPhase.clean (board (armed s)) Handoff.Boot.
    Proof. exact (proj2 (proj2 (proj2 (proj2 (boot s))))). Qed.
    Theorem finished s es ps u m c:bounded es -> wire s es ps u m (Some c) ->
      started s /\ TreeGuardLink.committed Handoff.Boot u c /\
      TreeTerminal.report gc cap xs n ys m c /\ result (ended s ps u) m c.
    Proof.
      intros B C. destruct (TreeTerminal.completed _ _ _ _ _ R _ _ _ _ _ _ _ (start s) B C)
        as [D Y]. refine (conj (boot s) (conj D (conj Y _))).
      pose proof (deny (ended s ps u) c D) as K.
      destruct Y as [[L|[Z A]] [_ [H F]]];unfold result.
      - destruct L as [-> _]. pose proof (proj1 (H eq_refl _) eq_refl) as J.
        destruct (observe m 0) as [g|r| | | ];try exact (conj eq_refl (conj J K)).
        + exact (conj eq_refl (conj (TreeStage.granted xs n ys g J) (accept (ended s ps u) g D))).
        + unfold TreeStage.decision in J. destruct (CatalogBytes.decode _ _);contradiction.
      - rewrite (F ltac:(lia)). exact (conj Z (conj A K)).
    Qed.
    Definition grants s es g v:=
      exists ps u m c,wire s es ps u m (Some c) /\
        observe m c=TreeStage.Admit g /\ v=approved (ended s ps u) (HostModule.file g).
    Theorem granted s es g v:bounded es -> grants s es g v ->
      TreeStage.grant_evidence xs n ys g /\
      TreeGuardPhase.clean (board v) (TreeGuardEnd.begin_at (HostModule.file g)).
    Proof.
      intros B [ps [u [m [c [C [E ->]]]]]].
      destruct (finished _ _ _ _ _ _ B C) as [_ [_ [_ W]]].
      unfold result in W. rewrite E in W. exact (conj (proj1 (proj2 W)) (proj2 (proj2 (proj2 W)))).
    Qed.
    Theorem closed s es ps u m c:bounded es -> wire s es ps u m (Some c) ->
      (forall g,observe m c<>TreeStage.Admit g) -> locked (ended s ps u).
    Proof.
      intros B C N. destruct (finished _ _ _ _ _ _ B C) as [_ [_ [_ W]]].
      unfold result in W. destruct (observe m c);[exfalso;eapply N;reflexivity|..];exact (proj2 (proj2 W)).
    Qed.
    Theorem timely:exists k,forall s es,served k es ->
      (exists ps u m c,wire s es ps u m (Some c)) /\
      (forall ps u m code,wire s es ps u m code -> code<>None) /\
      (fits -> forall g,(exists v,grants s es g v) <-> decision (TreeStage.Admit g)).
    Proof.
      destruct (TreeTerminal.all gc cap xs n ys R) as [k T].
      exists k. intros s es [B N].
      destruct (proj2 (proj2 (T _ (chip (stage s)) _ (start s) B)) N) as [X [Y W]].
      split;[exact X|]. split.
      - intros ps u m c C. destruct (Y _ _ _ _ C) as [d [-> _]]. discriminate.
      - intros F g. rewrite <-(W F (TreeStage.Admit g)). split.
        + intros [v [ps [u [m [c [C [V _]]]]]]]. exists ps,u,m,c. now split.
        + intros [ps [u [m [c [C V]]]]]. eexists. exists ps,u,m,c.
          exact (conj C (conj V eq_refl)).
    Qed.
  End Install.
End TreeHandoff.
