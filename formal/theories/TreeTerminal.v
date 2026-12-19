(* SPDX-License-Identifier: Apache-2.0 *)
(* A complete invocation of the finite storage backend has a unique
   result. The guard can reconstruct that result from serialized pins.
   No trace, step count, or successful allocation is assumed. *)
From Sable Require Export TreeQuota TreeBoard.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeTerminal.
  Local Open Scope N_scope.
  Local Opaque TreeInit.start TreeArena.move TreeArena.usage TreeBus.memory
    TreeQuota.memory TreeQuota.device Closed.run PowerModel.circuit Sequential.tick
    TreeGuardRun.latch TreeGuardRun.output TreeGuardEvents.trace.
  Local Notation idle:=Peripheral.Idle.
  Local Notation cold:=TreeGuardBus.reset.
  Local Notation t:=Handoff.Boot.
  Local Notation net:=PowerModel.circuit.
  Definition bank:=(TreeBus.slots*TreeArena.arena)%type.
  Section Invocation.
    Context (gc:TreeArena.policy) (cap:N) (xs:list N) (n:N) (ys:list N).
    Local Notation io:=(TreeQuota.memory gc cap).
    Local Notation a:=(TreeInit.start xs n ys).
    Local Notation m:=(TreeBoard.initial xs n ys).
    Local Notation ws:=(Request.prepare (xs,n,ys)).
    Local Notation run:=(TreeQuota.engine gc cap a).
    Definition success (s:bank) c:=c=0 /\ TreeBus.x0 (fst s)=0 /\
      TreeArena.relates (snd s) (TreeImage.final ws).
    Definition finished (s:bank) c:=success s c \/
      (c=10 /\ exists q,TreeQuota.denied gc cap s q).
    Definition fits:=exists count b,TreeBudget.accepted gc cap count a b.
    Definition certified (z:Closed.result bank):=
      (success (Closed.state z) (Closed.status z) \/ TreeQuota.accident gc cap z) /\
      (fits -> success (Closed.state z) (Closed.status z)).
    Hypothesis R:TreeArena.relates a (TreeImage.initial xs n ys).
    Definition live:=Restriction.productive io m idle PhysicalState.empty.
    Theorem execution:live /\
      exists count k z, (TreeArena.usage a+count<=cap -> fits) /\
        (k<=S (TreeDelivery.cycles count))%nat /\ run k z /\ certified z.
    Proof.
      destruct (TreeBudget.profile xs n ys a R)
        as [count [v [_ [_ [_ [_ M]]]]]].
      destruct (proj1 (M gc (TreeArena.usage a+count)) (N.le_refl _)) as [b K].
      pose proof (TreeQuota.uncapped _ _ _ _ _ _ _ (TreeQuota.replay _ _ _ _ _ K)) as T.
      split;[exact (TreeQuota.raw_live _ _ _ _ _ T)|].
      destruct (TreeQuota.classified gc cap _ _ _ T) as [j [z [N0 [D Y]]]].
      exists count,j,z. split.
      - intro L. destruct (proj1 (M gc cap) L) as [u P]. now exists count,u.
      - split;[exact N0|]. split;[exact D|]. split.
        + destruct Y as [[S0 [X E]]|A];[left|now right]. split;[exact S0|].
          split;[exact X|]. subst b. exact (proj2 (proj2 (M gc _) _ _ K)).
        + intros [l [u H]].
          destruct (TreeQuota.certified _ _ _ _ _ H) as [w [J [[S0 [X E]] _]]].
          unfold TreeQuota.engine in J,D.
          destruct (Closed.exact_run _ _ _ _ _ _ _ D GateDialogue.cold) as [U _].
          destruct (Closed.exact_run _ _ _ _ _ _ _ J GateDialogue.cold) as [_ A].
          rewrite <-(U _ _ (A (fun _=>O))). split;[exact S0|]. split;[exact X|].
          subst u. exact (proj2 (proj2 (M gc _) _ _ H)).
    Qed.
    Definition connected q rho es:=TreeGuardFabric.circuit io m q net rho cold es.
    Definition trace q rho es ps:=TreeGuardEvents.trace io q m es
      (GateDialogue.history net (Sequential.tick net rho cold) ps).
    Definition transitions q rho es z:=
      (exists ps u b code,connected q rho es ps u b code) /\
      (forall ps u b c,connected q rho es ps u b (Some c) ->
        TreeGuardLink.committed t u c /\ b=Closed.state z /\ c=Closed.status z /\
        trace q rho es ps=Some z) /\
      (forall ps u b,connected q rho es ps u b None ->
        exists s,TreeGuardPhase.linked u t s).
    Theorem response q rho es k z:run k z -> TreeGuardPhase.clean q t ->
      Forall TreeGuardStore.bounded es -> transitions q rho es z.
    Proof.
      intros D H B.
      destruct (TreeGuardFabric.behavior io t m q net rho cold es Routed.ground PowerInstance.edge
        eq_refl eq_refl H B (proj1 execution)) as [U K].
      split;[exact U|]. split.
      - intros ps u b c C. destruct (K _ _ _ _ C) as [[|w|] [W [J Y]]];
          [contradiction| |destruct J as [J _];discriminate].
        destruct J as [F [L Q]]. injection F as ->.
        assert (E:w=z).
        { exact (proj1 (GateDialogue.executable _ _ _ _ _ net Routed.ground PowerInstance.edge D
            rho cold eq_refl) _ _ Y). }
        subst w. split;[exact Q|]. split;[exact L|]. split;[reflexivity|].
        assert (I:TreeGuardStore.connections (GateDialogue.history net (Sequential.tick net rho cold) ps)).
        { rewrite (GateDialogue.reset _ rho cold ps Routed.ground PowerInstance.edge eq_refl).
          apply TreeGuardStore.history. }
        exact (TreeGuardEvents.replay io t eq_refl _ _ _ _ _ W ltac:(discriminate) I _ _ H B eq_refl).
      - intros ps u b C. destruct (K _ _ _ _ C) as [[|w|s r j l] [_ [J _]]];
          [contradiction|destruct J as [J _];discriminate|].
        exists s. exact (proj2 (proj2 J)).
    Qed.
    Theorem fair q rho es k z:run k z -> TreeGuardPhase.clean q t ->
      Forall TreeGuardStore.bounded es ->
      (k<=TreeGuardTrace.turns (map TreeGuardStore.noise es))%nat ->
      (exists ps u,connected q rho es ps u (Closed.state z) (Some (Closed.status z))) /\
      (forall ps u b c,connected q rho es ps u b c -> c=Some (Closed.status z)).
    Proof.
      intros D H B L. destruct (TreeGuardFabric.exact io t m q net rho cold es
        Routed.ground PowerInstance.edge eq_refl eq_refl H B k z D L) as [ps [u [C _]]].
      split;[now exists ps,u|]. intros vs v b c F.
      exact (proj2 (proj2 (proj2 (TreeGuardFabric.unique io m q net rho cold es
        Routed.ground PowerInstance.edge eq_refl _ _ _ _ _ _ _ _ F C)))).
    Qed.
    Theorem decode b c:success b c ->
      forall v,TreeBoard.observed xs n ys b c=v <-> TreeStage.decision xs n ys v.
    Proof.
      intros [Z [L G]] v. unfold TreeBoard.observed,TreeCircuit.observed.
      apply TreeStage.classified. split;[exact Z|]. split;[exact L|].
      exact (TreeRead.exact _ _ G).
    Qed.
    Definition report b c:=finished b c /\
      (fits -> c=0) /\
      (c=0 -> forall v,TreeBoard.observed xs n ys b c=v <-> TreeStage.decision xs n ys v) /\
      (c<>0 -> TreeBoard.observed xs n ys b c=TreeStage.Fault).
    Theorem completed q rho es ps u b c:
      TreeGuardPhase.clean q t -> Forall TreeGuardStore.bounded es ->
      connected q rho es ps u b (Some c) ->
      TreeGuardLink.committed t u c /\ report b c.
    Proof.
      intros H B C. destruct (proj2 execution) as [j [k [z [_ [_ [E [Y F]]]]]]].
      destruct (proj1 (proj2 (response q rho es k z E H B)) _ _ _ _ C) as [T [-> [-> _]]].
      split;[exact T|]. split.
      - destruct Y as [L|[V [r [X _]]]];[now left|right].
        split;[exact V|now exists r].
      - split;[intro J;exact (proj1 (F J))|].
        destruct Y as [L|[V G]].
        + split;[intro;now apply decode|]. intro W. contradiction (W (proj1 L)).
        + rewrite V. split;[discriminate|intros _;reflexivity].
    Qed.
    Definition produced q rho es v:=exists ps u b c,connected q rho es ps u b (Some c) /\
      TreeBoard.observed xs n ys b c=v.
    Theorem all:exists k,
      forall q rho es,TreeGuardPhase.clean q t -> Forall TreeGuardStore.bounded es ->
      (exists ps u b code,connected q rho es ps u b code) /\
      (forall ps u b,connected q rho es ps u b None -> exists s,TreeGuardPhase.linked u t s) /\
      ((k<=TreeGuardTrace.turns (map TreeGuardStore.noise es))%nat ->
        (exists ps u b c,connected q rho es ps u b (Some c)) /\
        (forall ps u b code,connected q rho es ps u b code ->
          exists c,code=Some c /\ TreeGuardLink.committed t u c /\ report b c) /\
        (fits -> forall v,produced q rho es v <-> TreeStage.decision xs n ys v)).
    Proof.
      destruct (proj2 execution) as [j [k [z [_ [_ [E [Y F]]]]]]].
      exists k. intros q rho es H B.
      destruct (response q rho es k z E H B) as [U [D L]].
      split;[exact U|]. split;[exact L|]. intro N.
      destruct (fair q rho es k z E H B N) as [[ps [u C]] K].
      split;[eexists _,_,_,_;exact C|]. split.
      - intros rs v b code A. specialize (K _ _ _ _ A). subst code.
        exists (Closed.status z). split;[reflexivity|]. exact (completed _ _ _ _ _ _ _ H B A).
      - intros P v. rewrite <-(decode _ _ (F P) v). split.
        + intros [vs [w [b [c [A V]]]]]. destruct (D _ _ _ _ A) as [_ [-> [-> _]]]. exact V.
        + intro J. eexists _,_,_,_. exact (conj C J).
    Qed.
  End Invocation.
End TreeTerminal.
