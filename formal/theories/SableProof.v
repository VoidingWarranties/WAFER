(* SPDX-License-Identifier: Apache-2.0 *)
(* Release statement. Both clients start from the same two byte streams,
   the same initialized indexed storage and the same circuit wires. *)
From Sable Require Export TreeEnvironment.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module SableProof.
  Import HostModule TreeBench.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeDock.wire
    TreeFinish.observed TreeInit.start TreeHandoff.wire PowerModel.circuit.
  Local Notation gc:=TreeProfile.collect.
  Local Notation cap:=TreeProfile.cap.
  Definition selected (p:TreeRunner.state*N):=match p with
    | (TreeRunner.Guest (EchoStation.Configured t),1)
    | (TreeRunner.Guest (EchoStation.Starting t _),2)=>Some (EchoPort.guest t)
    | _=>None end.
  Lemma stage d g:selected (TreeRunner.stage d)=Some g <-> d=TreeStage.Admit g.
  Proof.
    destruct d as [b| | | | ];try solve [split;discriminate].
    rewrite TreeRunner.admission. destruct (Entry.start _);
      change (Some b=Some g <-> TreeStage.Admit b=TreeStage.Admit g);split;congruence.
  Qed.
  Section Input.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation bounded:=TreeHandoff.bounded.
    Local Notation wire:=(TreeDock.wire xs n ys).
    Local Notation load:=(TreeRunner.Loading xs n ys).
    Local Notation grant:=(TreeHandoff.grants gc cap xs n ys).
    Local Notation generation:=(TreeSystem.generation gc cap xs n ys).
    Local Notation response:=(EndToEnd.response xs n ys).
    Local Notation allowed:=(TreeProfile.permitted xs n ys).
    Definition handed s es g v:=
      exists ps u a p,wire s es ps u a (Some 0) /\
        TreeRunner.prepare (load a)=Some p /\ selected p=Some g /\
        v=approved (TreeHandoff.ended s ps u) (file g).
    Definition hosted s es g rs last:=bounded es /\
      exists v,handed s es g v /\ TreeGuest.stream g None v rs last.
    Definition realized s es d g rs last:=exists v ts,
      handed s es g v /\ TreeEchoWire.live g d O None v ts last /\
      map EchoCheck.output ts=rs /\ TreeGuest.stream g None v rs last.
    Definition finished:=forall s es g rs last,hosted s es g rs last ->
      response g rs /\ Forall TreeEffects.allowed rs /\
      TreeSystem.specification xs n ys g rs last /\
      (TreeSystem.ordinary rs=true -> TreeSystem.permitted xs n ys g rs last).
    Definition prefixes:=forall s es g v rs prev q cmd a ds,
      bounded es -> handed s es g v ->
      TreePending.chain g None v rs prev q -> TagChoice.permits g prev cmd a ->
      Forall TreeGuardStore.bounded ds ->
      TreeStage.grant_evidence xs n ys g /\
      (exists ps u b c,TreeOpen.wire g prev a q ds ps u b c) /\
      (forall ps u b c,TreeOpen.wire g prev a q ds ps u b c ->
        TreePending.answer xs n ys g rs prev q cmd a ds ps u b c).
    Definition executions:=exists k,forall s es,bounded es ->
      TreeResult.accounted xs n ys s es /\
      (served k es ->
        (forall ps u a c,wire s es ps u a c -> c<>None) /\
        (forall v,TreeDock.verdict xs n ys s es v <-> allowed v) /\
        forall d,TreeBenchCalls.fair d -> forall g rs,
          ((exists last,hosted s es g rs last) <-> response g rs) /\
          (response g rs -> exists last,realized s es d g rs last)).
    Definition clients:=forall (hf:eqtype.Equality.type) (h:host hf)
      (x:eqtype.Equality.sort (host_state h)) (s:store_record (eqtype.Equality.sort hf)) d e,
      CatalogBytes.decode n ys=Some e -> Claims.synced s d e ->
      TreeEnvironment.profile h x s d e xs n ys.
    Hypothesis I:TreeProfile.input xs n ys.
    Theorem handoff s es g v:bounded es -> (handed s es g v <-> grant s es g v).
    Proof.
      intro B. change (handed s es g v <-> TreeHandoff.grants TreeDock.collect TreeDock.cap xs n ys s es g v).
      rewrite <-TreeDock.grant. split.
      - intros [ps [u [a [p [W [T [S H]]]]]]].
        cbn [TreeRunner.prepare] in T. injection T as <-.
        exists ps,u,a,0. exact (conj W (conj (proj1 (stage _ _) S) H)).
      - intros [ps [u [a [c [W [T H]]]]]].
        destruct (TreeResult.result _ _ _ I _ _ _ _ _ _ B W) as [_ [_ R]].
        unfold TreeResult.closing in R. rewrite T in R. destruct R as [-> _].
        exists ps,u,a,(TreeRunner.stage (TreeStage.Admit g)).
        split;[exact W|]. split.
        + cbn [TreeRunner.prepare]. now rewrite T.
        + exact (conj (proj2 (stage _ _) eq_refl) H).
    Qed.
    Lemma same s es g rs last:hosted s es g rs last <-> generation s es g rs last.
    Proof.
      split;intros [B [v [H E]]];split;try exact B;exists v;split;try exact E.
      - exact (proj1 (handoff _ _ _ _ B) H).
      - exact (proj2 (handoff _ _ _ _ B) H).
    Qed.
    Theorem sound:finished.
    Proof.
      intros s es g rs last H.
      exact (EndToEnd.sound _ _ _ I _ _ _ _ _ (proj1 (same _ _ _ _ _) H)).
    Qed.
    Theorem partial:prefixes.
    Proof.
      intros s es g v rs prev q cmd a ds B G.
      exact (EndToEnd.partial _ _ _ I s es g v rs prev q cmd a ds B (proj1 (handoff _ _ _ _ B) G)).
    Qed.
    Theorem complete:executions.
    Proof.
      destruct (EndToEnd.complete _ _ _ I) as [k T]. exists k.
      intros s es B. destruct (T s es B) as [A E]. split.
      - exact (TreeResult.progress _ _ _ I _ _ B A).
      - intro Y. destruct (E Y) as [N [V J]]. split.
        + intros ps u a c R. destruct (TreeDock.forward _ _ _ _ _ _ _ _ _ R) as [b [H _]].
          exact (N _ _ _ _ H).
        + split;[intro v;now rewrite TreeResult.verdict|].
          intros d F g rs. destruct (J d F g rs) as [Q L]. split.
          * rewrite <-Q. split;intros [last H];exists last.
            -- exact (proj1 (same _ _ _ _ _) H).
            -- exact (proj2 (same _ _ _ _ _) H).
          * intro R. destruct (L R) as [last [v [ts [G H]]]].
            exists last,v,ts. exact (conj (proj2 (handoff _ _ _ _ B) G) H).
    Qed.
    Theorem arbitrary:clients.
    Proof. intros hf h x s d e C K. exact (TreeEnvironment.correct h x s d e xs n ys I C K). Qed.
  End Input.
  Theorem sable:TreeGuardEnd.physical /\ EndToEnd.firmware /\
    forall xs n ys,TreeProfile.input xs n ys ->
      EndToEnd.loader xs n ys /\ finished xs n ys /\ prefixes xs n ys /\
      executions xs n ys /\ clients xs n ys.
  Proof.
    split;[exact TreeGuardEnd.exact|]. split;[exact TreeHost.admitted|].
    intros xs n ys I. exact (conj (proj1 (EndToEnd.implementation _ _ _ I))
      (conj (sound _ _ _ I) (conj (partial _ _ _ I)
        (conj (complete _ _ _ I) (arbitrary _ _ _ I))))).
  Qed.
End SableProof.
