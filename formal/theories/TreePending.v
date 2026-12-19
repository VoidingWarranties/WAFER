(* SPDX-License-Identifier: Apache-2.0 *)
(* Any number of completed, restartable commands followed by a call
   stopped at an arbitrary edge, even in the middle of a write. *)
From Sable Require Export TreeOpen TreeSystem.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreePending.
  Local Open Scope N_scope.
  Import HostModule TreeBench TreeTurns.
  Local Opaque TreeGuardRun.restore TreeGuardRun.latch TreeGuardRun.output
    TreeGuardLink.connected TreeGuardEvents.trace GateDialogue.history PowerModel.circuit
    EchoGuest.reset EchoGuest.prepare TagChoice.next.
  Local Notation first:=EchoStation.first.
  Local Notation live:=EchoRam.live.
  Local Notation obs:=EchoCheck.observation.
  Local Notation clean:=TreeGuardPhase.clean.
  Local Notation begin_at:=TreeGuardSession.begin_at.
  Local Notation active:=TreeBenchCalls.active.
  Inductive chain (g:guest):option live->state->list obs->option live->state->Prop:=
    | stop prev q:chain g prev q [] prev q
    | run prev q cmd a ds ps u m c tail out last:
      TagChoice.permits g prev cmd a ->
      phase g prev a q ds ps u m c ->
      TagChoice.next g a m c=Some (Tagged.idle g (Some m)) ->
      chain g (Some m) (advance (active q a) ps u) tail out last ->
      chain g prev q (TagChoice.observe g a m c (time g prev a q ds ps)::tail) out last.
  Definition waiting g prev q original x st:=
    RamPort.both EchoRam.paired prev original /\ GuestImage.permits original /\
    EchoHistory.before g original x st /\ clean (board q) (begin_at (file g) (first prev)).
  Theorem past g prev q rs out last:HostModule.ready g -> chain g prev q rs out last ->
    forall old x st,waiting g prev q old x st ->
    exists ts final y v,map EchoCheck.output ts=rs /\ GuestEffects.history g old x st ts y v /\
      waiting g out last final y v.
  Proof.
    intros R W. induction W as [prev q|prev q cmd a ds ps u m c tail out last A T M _ IH];
      intros old x st H.
    - exists [],old,x,st. split;[reflexivity|]. split;[constructor|exact H].
    - destruct H as [B [S [I Q]]].
      destruct (TreeTurns.decode _ _ _ _ _ _ _ _ _ _ R B T) as [z [J [<- [D P]]]].
      destruct (EchoChoice.allowed _ _ _ _ (proj1 (TagChoice.launch _ _ _ _) A)) as [K _].
      pose proof (EchoChoice.typed_request _ _ _ R K) as E.
      destruct (I _ E) as [b [F V]].
      pose proof (TreeBench.physical _ _ _ _ _ _ (proj1 T) J) as Y.
      change (TreeGuardEnd.actual (EchoGuest.model g) (EchoGuest.prepare g old a)
        (board (active q a)) u z) in Y. rewrite F in Y.
      pose proof (TreeEchoSchedule.productive _ x _ _ _ R E V) as L.
      pose proof (TreeBenchCalls.gap_ok _ _ _ _ _ q K Q) as U.
      destruct (TreeGuardEnd.finish _ _ _ _ (TreeGuardSession.run a)
        (proj2 (proj2 (proj2 U))) L _ _ Y) as [C [N _]].
      rewrite TreeGuardSession.private in C.
      pose proof (TreeGuardSystem.implements _ _ _ _ (TreeGuardSystem.connection _ false _ L) C) as Z.
      pose proof (GuestImage.before _ _ _ _ _ _ R E S F V) as X.
      destruct (GuestService.checked _ _ R _ _ _ _ E V X Z) as [[G _] O].
      destruct (EchoReturn.checked _ _ _ _ _ _ R E V Z O) as [y [v [b' [end0 R0]]]].
      change (clean u (Handoff.next (TreeGuardSession.engine a) (TreeGuardPhase.exit (Closed.status z)))) in N.
      rewrite (TreeGuardSession.resume _ _ (proj1 (TagChoice.again _ _ _ _) M)) in N.
      pose proof (EchoHistory.advance _ _ _ _ _ _ _ _ _ _ R E R0) as H0.
      destruct (IH (Some (Closed.state z)) y v (conj P (conj G (conj H0 N))))
        as [ts [final [w [s [<- [K0 W0]]]]]].
      exists ((a,z)::ts),final,w,s.
      split;[exact (f_equal (fun b=>b::map EchoCheck.output ts) (eq_sym (TagChoice.visible _ _ _ _ _ _ _ A P D)))|].
      split;[|exact W0].
      eapply GuestEffects.step;[exact F|exact (EchoChoice.resolved _ _ _ R K)|exact V|
        exact (GuestEffects.result _ _ _ _ _ _ _ _ _ _ O R0)|].
      pose proof (proj1 R0) as X0. change (@Closed.state EchoRam.model z=(y,b')) in X0.
      replace (fst (@Closed.state EchoRam.model z)) with y by now rewrite X0. exact K0.
  Qed.
  Lemma join g prev q rs out last:chain g prev q rs out last ->
    forall ys s,TreeGuest.stream g out last ys s ->
      TreeGuest.stream g prev q (rs++ys) s.
  Proof.
    intro W. induction W as [prev q|prev q cmd a ds ps u m c tail out last A T M W IH];
      intros ys s Y;[exact Y|]. cbn [app].
    eapply TreeGuest.run;[exact A|exact T|intros _;exact M|exact (IH _ _ Y)].
  Qed.
  Definition prefix g rs prev q cmd a ds ps u b:=
    exists ts old x st m,
      map EchoCheck.output ts=rs /\
      GuestEffects.history g None [] (final g) ts x st /\
      waiting g prev q old x st /\
      EchoGuest.prepare g old a=(x,m) /\
      EchoChoice.choose g (first prev) cmd=Some a /\
      EchoChoice.selected g a /\ EchoReady.invocation g a st m /\
      TreeOpen.facts g a x st m q ds ps u b.
  Theorem any g init rs prev q cmd a ds:HostModule.ready g ->
    clean (board init) (TreeGuardEnd.begin_at (file g)) ->
    chain g None init rs prev q -> TagChoice.permits g prev cmd a ->
    Forall TreeGuardStore.bounded ds ->
    (exists ps u b c,TreeOpen.wire g prev a q ds ps u b c) /\
    (forall ps u b,TreeOpen.wire g prev a q ds ps u b None ->
      prefix g rs prev q cmd a ds ps u b).
  Proof.
    intros R Q W L D. pose proof (EchoHistory.initial _ R) as H.
    destruct (past _ _ _ _ _ _ R W None [] (final g) (conj I (conj I (conj H Q))))
      as [ts [old [x [st [M [Y T]]]]]].
    pose proof (proj1 (TagChoice.launch _ _ _ _) L) as U.
    destruct (EchoChoice.allowed _ _ _ _ U) as [A _].
    pose proof (EchoChoice.typed_request _ _ _ R A) as E.
    destruct T as [B [S [I0 Z]]]. destruct (I0 _ E) as [m [K V]].
    pose proof (GuestImage.before _ _ _ _ _ _ R E S K V) as G.
    destruct (TreeOpen.circuit _ _ _ _ _ _ _ _ _ R E V B K G
      (TreeBenchCalls.gap_ok _ _ _ _ _ q A Z) D) as [C O].
    split;[exact C|]. intros ps u b J. exists ts,old,x,st,m.
    split;[exact M|]. split;[exact Y|]. split;[exact (conj B (conj S (conj I0 Z)))|].
    exact (conj K (conj U (conj (EchoChoice.resolved _ _ _ R A) (conj V (O _ _ _ J))))).
  Qed.
  Section System.
    Context (gc:TreeArena.policy) (cap:N) (xs:list N) (n:N) (ys:list N).
    Definition answer g rs prev q cmd a ds ps u b c:=
      match c with
      | None=>prefix g rs prev q cmd a ds ps u b
      | Some status=>
        let messages:=rs++[TagChoice.observe g a b status (time g prev a q ds ps)] in
        let last:=advance (active q a) ps u in
        Forall TreeEffects.allowed messages /\ TreeSystem.specification xs n ys g messages last
      end.
    Theorem system s es g v rs prev q cmd a ds:TreeInit.input xs n ys ->
      TreeHandoff.bounded es -> TreeHandoff.grants gc cap xs n ys s es g v ->
      chain g None v rs prev q -> TagChoice.permits g prev cmd a ->
      Forall TreeGuardStore.bounded ds ->
      TreeStage.grant_evidence xs n ys g /\
      (exists ps u b c,TreeOpen.wire g prev a q ds ps u b c) /\
      (forall ps u b c,TreeOpen.wire g prev a q ds ps u b c ->
         answer g rs prev q cmd a ds ps u b c).
    Proof.
      intros X B G H L D.
      destruct (TreeHandoff.granted _ _ _ _ _ (proj1 (TreeInit.certified _ _ _ X))
        _ _ _ _ B G) as [R Q].
      destruct (any _ _ _ _ _ _ _ _ (proj1 R) Q H L D) as [W Y].
      split;[exact R|]. split;[exact W|].
      intros ps u b [c|] U;[|exact (Y _ _ _ U)].
      set (messages:=rs++[TagChoice.observe g a b c (time g prev a q ds ps)]).
      set (last:=advance (active q a) ps u).
      assert (P:TreeSystem.generation gc cap xs n ys s es g messages last).
      { split;[exact B|]. exists v. split;[exact G|]. apply (join _ _ _ _ _ _ H).
        eapply TreeGuest.run;[exact L|exact (conj D U)|intros F;contradiction|].
        constructor. exact I. }
      exact (conj (TreeSystem.statuses _ _ _ _ _ X _ _ _ _ _ P)
        (TreeSystem.refine _ _ _ _ _ X _ _ _ _ _ P)).
    Qed.
  End System.
End TreePending.
