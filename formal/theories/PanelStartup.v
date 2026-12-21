(* SPDX-License-Identifier: Apache-2.0 *)
(* All boot outcomes, including interruption, bad catalogs, malformed
   input, resource refusal and the separate quota exit. *)
From WAFER Require Export PanelBoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelStartup.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardLink.connected
    GateDialogue.history PowerModel.circuit TreeDock.wire TreeFinish.observed.
  Section Layout.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation bounded:=TreeHandoff.bounded.
    Local Notation boot:=(PanelBoot.boot b R xs n ys).
    Local Notation grant:=(PanelBoot.grant b R xs n ys).
    Local Notation physical:=(Panel.physical b R).
    Local Notation wire:=(TreeDock.wire xs n ys).
    Local Notation observed:=(TreeFinish.observed xs n ys).
    Local Notation end_at:=TreeHandoff.ended.
    Local Notation admit:=TreeStage.Admit.
    Local Notation deny:=(PanelBoot.deny b R xs n ys).
    Local Notation possible:=(TreeProfile.permitted xs n ys).
    Local Notation locked:=TreeHandoff.locked.
    Definition account s es:=
      (exists ps u a c l,boot s es ps u a c l) /\
      (forall ps u a c l,boot s es ps u a c l ->
        physical s l (end_at s ps u) /\
        match c with
        | None=>exists r,TreeGuardPhase.linked u Handoff.Boot r
        | Some j=>TreeGuardLink.committed Handoff.Boot u j /\
          TreeResult.completed xs n ys a j /\ TreeResult.closing xs n ys (end_at s ps u) a j
        end) /\
      (forall ps u a c l,deny s es ps u a c l ->
        physical s l (refused (end_at s ps u)) /\ locked (end_at s ps u) /\ possible (observed a c)) /\
      (forall g v l,grant s es g v l ->
        physical s l v /\ TreeStage.grant_evidence xs n ys g /\
        TreeGuardPhase.clean (board v) (TreeGuardEnd.begin_at (HostModule.file g))).
    Definition terminal s es d:=match d with
      | admit g=>exists v l,grant s es g v l
      | _=>exists ps u a c l,deny s es ps u a c l /\ observed a c=d
      end.
    Definition coverage:=exists k,forall s es,bounded es -> account s es /\
      (served k es ->
        (forall ps u a c l,boot s es ps u a c l -> c<>None) /\
        (exists v,terminal s es v) /\
        (forall v,terminal s es v <-> possible v)).
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis I:TreeProfile.input xs n ys.
    Local Notation exact:=(PanelBoot.exact _ _ _ _ _ B H).
    Lemma accounted s es:bounded es -> TreeResult.accounted xs n ys s es -> account s es.
    Proof.
      intros L [_ [[ps [u [a [c W]]]] [N C]]]. split.
      - exists ps,u,a,c. exact (proj2 (exact _ _ _ _ _ _) W).
      - split.
        + intros ys0 w m j l P. split;[exact (PanelBoot.contiguous _ _ _ _ _ B H _ _ _ _ _ _ _ P)|].
          pose proof (proj1 (exact _ _ _ _ _ _) (ex_intro _ l P)) as V.
          destruct j;[exact (C _ _ _ _ V)|exact (N _ _ _ V)].
        + split.
          * intros ys0 w m j l D.
            destruct (proj1 (PanelBoot.rejected _ _ _ _ _ B H I _ _ _ _ _ _ L)
              (ex_intro _ l D)) as [T A].
            destruct (C _ _ _ _ T) as [_ [[_ [_ [Y _]]] O]].
            split;[exact (PanelBoot.refusal _ _ _ _ _ B H _ _ _ _ _ _ _ D)|].
            split;[|exact (proj1 (Y _) eq_refl)].
            unfold TreeResult.closing in O. destruct (observed m j);try exact O.
            exfalso. exact (A _ eq_refl).
          * intros g v l G. exact (conj (PanelBoot.delivery _ _ _ _ _ B H _ _ _ _ _ G)
              (PanelBoot.accepted _ _ _ _ _ B H I _ _ _ _ _ L G)).
    Qed.
    Lemma admission s es g v:bounded es ->
      ((exists l,grant s es g v l) <-> TreeDock.grants xs n ys s es g v).
    Proof.
      intro L. rewrite (PanelBoot.exposed _ _ _ _ _ B H I _ _ _ _ L),
        (WAFERProof.handoff _ _ _ I _ _ _ _ L),TreeDock.grant. reflexivity.
    Qed.
    Theorem same s es d:bounded es -> (terminal s es d <-> TreeDock.verdict xs n ys s es d).
    Proof.
      intro L.
      assert (Q:forall r,(forall g,r<>admit g) ->
          ((exists ps u a c l,deny s es ps u a c l /\ observed a c=r) <->
            TreeDock.verdict xs n ys s es r)).
      { intros r N. split.
        - intros [ps [u [a [c [l [T E]]]]]]. exists ps,u,a,c.
          exact (conj (proj1 (proj1 (PanelBoot.rejected _ _ _ _ _ B H I _ _ _ _ _ _ L)
            (ex_intro _ l T))) E).
        - intros [ps [u [a [c [W E]]]]].
          assert (A:forall g,observed a c<>admit g) by (rewrite E;exact N).
          destruct (proj2 (PanelBoot.rejected _ _ _ _ _ B H I _ _ _ _ _ _ L)
            (conj W A)) as [l T]. exists ps,u,a,c,l. exact (conj T E). }
      destruct d as [g|r| | | ]. 2,3,4,5:apply Q;intros;discriminate.
      split.
      - intros [v G]. destruct (proj1 (admission _ _ _ _ L) G) as [ps [u [a [c [W [E _]]]]]].
        exists ps,u,a,c. exact (conj W E).
      - intros [ps [u [a [c [W E]]]]]. exists (approved (end_at s ps u) (HostModule.file g)).
        apply (proj2 (admission _ _ _ _ L)). exists ps,u,a,c. exact (conj W (conj E eq_refl)).
    Qed.
    Theorem precise:coverage.
    Proof.
      destruct (TreeResult.finish _ _ _ I) as [k T]. exists k. intros s es L.
      destruct (T s es L) as [A Q]. split;[exact (accounted _ _ L A)|].
      intro D. destruct (Q D) as [N [[ps [u [a [c W]]]] Y]].
      split.
      - intros qs v m j l P. exact (N _ _ _ _ (proj1 (exact _ _ _ _ _ _) (ex_intro _ l P))).
      - split.
        + exists (observed a c). apply (proj2 (same _ _ _ L)).
          exists ps,u,a,c. exact (conj W eq_refl).
        + intro d. rewrite (same _ _ _ L). exact (Y d).
    Qed.
  End Layout.
End PanelStartup.
