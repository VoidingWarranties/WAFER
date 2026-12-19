(* SPDX-License-Identifier: Apache-2.0 *)
(* One log spans the cold command, all three guard reset gaps, the
   private evaluator and, on completion, a grant or denial command. *)
From Sable Require Export Panel SableProof.
From Coq Require Import List NArith Bool.
Import ListNotations TreeBench.
Module PanelBoot.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.output TreeGuardRun.latch TreeGuardLink.connected
    PowerModel.circuit GateDialogue.history Sequential.tick TreeDock.initial
    TreeDock.wire TreeFinish.observed TreeBench.pins TreeBench.sample.
  Definition command g:=Admit (TreeGuardEnd.starts (HostModule.file g)).
  Local Notation end_at:=TreeHandoff.ended.
  Section Input.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation wire:=(TreeDock.wire xs n ys).
    Local Notation load:=(TreeRunner.Loading xs n ys).
    Local Notation observed:=(TreeFinish.observed xs n ys).
    Definition boot s es ps u a c l:=exists lead h,
      Panel.commands b R s Panel.cold_start lead (armed s) /\
      Panel.blocks b R TreeDock.device (TreeDock.initial xs n ys) (armed s)
        es ps h u a c /\ l=Panel.plus lead (Panel.Log ps h).
    Definition grant s es g v l:=exists ps u a p h w,
      boot s es ps u a (Some 0) h /\
      TreeRunner.prepare (load a)=Some p /\ SableProof.selected p=Some g /\
      Panel.control b R (end_at s ps u) (command g) w /\
      v=approved (end_at s ps u) (HostModule.file g) /\ l=Panel.plus h w.
    Definition deny s es ps u a c l:=exists lead w,
      boot s es ps u a (Some c) lead /\
      (forall g,observed a c<>TreeStage.Admit g) /\
      Panel.control b R (end_at s ps u) Deny w /\ l=Panel.plus lead w.
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Lemma contiguous s es ps u a c l:boot s es ps u a c l ->
      Panel.physical b R s l (end_at s ps u).
    Proof.
      intros [lead [h [D [[T _] ->]]]].
      exact (Panel.join b R B H _ _ _ _ _ (Panel.readout _ _ B H _ _ _ _ D) T).
    Qed.
    Theorem exact s es ps u a c:(exists l,boot s es ps u a c l) <-> wire s es ps u a c.
    Proof.
      pose proof (Panel.service b R B H TreeDock.device (TreeDock.initial xs n ys)
        (armed s) es ps u a c) as W.
      split.
      - intros [l [lead [h [_ [T _]]]]]. exact (proj1 W (ex_intro _ h T)).
      - intro T. destruct (Panel.reset _ _ B H s) as [lead D].
        destruct (proj2 W T) as [h A].
        exists (Panel.plus lead (Panel.Log ps h)),lead,h. exact (conj D (conj A eq_refl)).
    Qed.
    Lemma delivery s es g v l:grant s es g v l -> Panel.physical b R s l v.
    Proof.
      intros [ps [u [a [p [h [w Y]]]]]]. destruct Y as [T [_ [_ [C [-> ->]]]]]. destruct C as [z [_ [_ [_ F]]]].
      exact (Panel.join _ _ B H _ _ _ _ _ (contiguous _ _ _ _ _ _ _ T) F).
    Qed.
    Lemma refusal s es ps u a c l:deny s es ps u a c l ->
      Panel.physical b R s l (refused (end_at s ps u)).
    Proof.
      intros [h [w [T [_ [[z [_ [_ [_ F]]]] ->]]]]].
      exact (Panel.join _ _ B H _ _ _ _ _ (contiguous _ _ _ _ _ _ _ T) F).
    Qed.
    Hypothesis I:TreeProfile.input xs n ys.
    Local Notation handed:=(SableProof.handed xs n ys).
    Lemma show s es ps u a c:TreeHandoff.bounded es -> wire s es ps u a (Some c) ->
      TreeResult.closing xs n ys (end_at s ps u) a c.
    Proof. intros L W. exact (proj2 (proj2 (TreeResult.result _ _ _ I _ _ _ _ _ _ L W))). Qed.
    Theorem exposed s es g v:TreeHandoff.bounded es ->
      ((exists l,grant s es g v l) <-> handed s es g v).
    Proof.
      intro L. split.
      - intros [l [ps [u [a [p [h [w Y]]]]]]]. destruct Y as [T [P [G [_ [E _]]]]].
        exists ps,u,a,p. exact (conj (proj1 (exact _ _ _ _ _ _) (ex_intro _ h T))
          (conj P (conj G E))).
      - intros [ps [u [a [p [W [P [G E]]]]]]].
        pose proof (show _ _ _ _ _ _ L W) as K.
        assert (A:observed a 0=TreeStage.Admit g).
        { cbn [TreeRunner.prepare] in P. injection P as <-. exact (proj1 (SableProof.stage _ _) G). }
        unfold TreeResult.closing in K. rewrite A in K.
        destruct (proj2 (exact _ _ _ _ _ _) W) as [h T].
        exists (Panel.plus h (Panel.single (sample (end_at s ps u)))),ps,u,a,p,h,
          (Panel.single (sample (end_at s ps u))).
        exact (conj T (conj P (conj G (conj (proj2 (Panel.boundary _ _ B H _ _ _)
          (conj (proj1 (proj2 (proj2 K))) eq_refl)) (conj E eq_refl))))).
    Qed.
    Theorem accepted s es g v l:TreeHandoff.bounded es -> grant s es g v l ->
      TreeStage.grant_evidence xs n ys g /\
      TreeGuardPhase.clean (board v) (TreeGuardEnd.begin_at (HostModule.file g)).
    Proof.
      intros L T.
      pose proof (proj1 (exposed _ _ _ _ L) (ex_intro _ l T)) as V.
      pose proof (proj1 (SableProof.handoff _ _ _ I _ _ _ _ L) V) as G.
      exact (TreeHandoff.granted TreeProfile.collect TreeProfile.cap _ _ _
        (proj1 (TreeProfile.start _ _ _ I)) _ _ _ _ L G).
    Qed.
    Theorem rejected s es ps u a c:TreeHandoff.bounded es ->
      ((exists l,deny s es ps u a c l) <->
        wire s es ps u a (Some c) /\ (forall g,observed a c<>TreeStage.Admit g)).
    Proof.
      intro L. split.
      - intros [l [h [w [T [A _]]]]].
        exact (conj (proj1 (exact _ _ _ _ _ _) (ex_intro _ h T)) A).
      - intros [W A]. pose proof (show _ _ _ _ _ _ L W) as K.
        assert (D:TreeHandoff.locked (end_at s ps u)).
        { unfold TreeResult.closing in K. destruct (observed a c);try exact K.
          exfalso. exact (A _ eq_refl). }
        destruct (proj2 (exact _ _ _ _ _ _) W) as [h T].
        exists (Panel.plus h (Panel.single (sample (end_at s ps u)))),h,
          (Panel.single (sample (end_at s ps u))).
        exact (conj T (conj A (conj (proj2 (Panel.boundary _ _ B H _ _ _)
          (conj (proj1 D) eq_refl)) eq_refl))).
    Qed.
  End Input.
End PanelBoot.
