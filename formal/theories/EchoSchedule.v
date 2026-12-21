(* SPDX-License-Identifier: Apache-2.0 *)
(* Wire histories of mixtures of native calls and directly
   dispatched imports. Start is optional and cannot be repeated. *)
From WAFER Require Export EchoHistory GuardSession.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoSchedule.
  Local Open Scope N_scope.
  Local Opaque GuardRun.restore GuardRun.latch GuardRun.output.
  Import HostModule EchoChoice GuardSession.
  Local Notation turn:=EchoGuest.turn.
  Local Notation clean:=GuardPhase.clean.
  Inductive series (g:guest):bool->option EchoRam.model->BitNet.frame->list turn->BitNet.frame->Prop:=
  | stop first prev q:(first=true -> Binary.start (file g)=None) -> series g first prev q [] q
  | invoke first prev q a l r t u (z:Closed.result EchoRam.model) tail last:
      permits g first a -> request a l r t ->
      GuardEnd.actual (EchoGuest.model g) (EchoGuest.prepare g prev a) (initialize a q l r t) u z ->
      (tail<>[] -> Session.may_continue a (Closed.status z)) ->
      series g false (Some (Closed.state z)) u tail last ->
      series g first prev q ((a,z)::tail) last.
  Lemma exports_only g first prev q ts last:
    series g first prev q ts last -> first=false ->
    Handoff.run Handoff.Ready (flat_map Session.action ts)=Handoff.Ready /\
    Handoff.count Handoff.starts Handoff.Ready (flat_map Session.action ts)=O.
  Proof.
    intro T. induction T as [first prev q A|first prev q a l r t u z tail last [N P] C K M R IH];
      intros ->;[now split|].
    cbn [flat_map Session.action fst snd app]. destruct (Session.key a) eqn:E;[|contradiction].
    unfold Session.finished_event. destruct (Closed.status z=?0);apply IH;reflexivity.
  Qed.
  Theorem publication g q ts last:series g true None q ts last ->
    let b:=file g in let events:=Session.schedule b ts in
    Handoff.run Handoff.Idle events=(if Session.released b ts then Handoff.Ready else Handoff.Aborted) /\
    Handoff.count Handoff.starts Handoff.Idle events=
      match Binary.start b with Some _=>1%nat|None=>O end.
  Proof.
    intros T b. unfold b. inversion T as [first prev s X|first prev s a l r t u z tail end0 [N P] C K M R];subst;
      unfold Session.schedule,Session.released.
    - specialize (X eq_refl). rewrite X. now split.
    - specialize (exports_only _ _ _ _ _ _ R eq_refl) as W.
      cbn [flat_map]. unfold Session.action. cbn [fst snd]. unfold Exports.first in P.
      change (mod_start (Binary.ast (file g))) with (Binary.start (file g)) in P.
      destruct (Session.key a) as [k|] eqn:E.
      + destruct P as [P _]. rewrite P. unfold Session.finished_event.
        destruct (Closed.status z=?0);exact W.
      + destruct P as [P _]. rewrite P. unfold Session.finished_event.
        destruct (N.eqb_spec (Closed.status z) 0) as [Z|Z].
        * change (Handoff.run Handoff.Ready (flat_map Session.action tail)=Handoff.Ready /\
            S (Handoff.count Handoff.starts Handoff.Ready (flat_map Session.action tail))=1%nat).
          now rewrite (proj1 W),(proj2 W).
        * assert (tail=[]).
          { destruct tail;[reflexivity|exfalso;exact (Z (proj2 (M ltac:(discriminate)) E))]. }
          subst tail. now split.
  Qed.
  Lemma productive g x a s m:ready g -> signature g a -> EchoReady.invocation g a s m ->
    Restriction.productive (EchoGuest.model g) (x,m) Peripheral.Idle PhysicalState.empty.
  Proof.
    intros R T I. destruct (EchoReady.dispatch _ _ _ _ R T I) as [A|K].
    - exact (GuardSystem.productive EchoHost.service Mailbox.wrap snd true (cpu g a)
        (Session.result a) (EchoGuest.model g) x _ _ _ _ (EchoReturn.supports _ _) A).
    - destruct (EchoRoot.completes _ _ _ _ x R T I K) as [c [d [es [_ [_ E]]]]].
      intro. left. eexists _,_. exact E.
  Qed.
  Theorem link g first prev q ts last:ready g -> series g first prev q ts last ->
    clean q (begin_at (file g) first) -> forall x s,EchoHistory.before g prev x s ->
    EchoHistory.meaning g prev x s ts /\
    clean last (Handoff.run (prior (file g) first) (flat_map Session.action ts)).
  Proof.
    intros R T. induction T as [first prev q N|
      first prev q a l r t u z tail last K L C G T IH];intros Q x s H.
    - split;[constructor|].
      unfold prior,begin_at,GuardEnd.begin_at,GuardEnd.starts in *.
      destruct first;[rewrite (N eq_refl) in *|];exact Q.
    - pose proof (typed_request _ _ _ R K) as E.
      destruct (H a E) as [m [J I]]. rewrite J in C.
      pose proof (productive _ x _ _ _ R E I) as P.
      destruct (GuardEnd.finish _ _ _ _ (run a) (launch _ _ _ _ _ _ _ _ _ K Q L) P _ _ C)
        as [F [D _]].
      rewrite (private a) in F.
      cbn [flat_map]. rewrite append,(schedule _ _ _ _ _ z K).
      pose proof (resolved _ _ _ R K) as A.
      pose proof (GuardSystem.implements _ _ _ _ (GuardSystem.connection _ false _ P) F) as W.
      destruct (N.eq_dec (Closed.status z) 10) as [B|B].
      + assert (tail=[]) by (destruct tail;[reflexivity|exfalso;exact (proj1 (G ltac:(discriminate)) B)]).
        subst tail. inversion T;subst. split;[eapply EchoHistory.failed;[exact J|exact A|exact I|exact B]|exact D].
      + destruct (EchoReturn.checked g a s m x z R E I W B) as [y [v [out [end0 V]]]].
        assert (Y:EchoHistory.meaning g (Some (Closed.state z)) y v tail /\
          clean last (Handoff.run (Handoff.next (engine a) (GuardPhase.exit (Closed.status z)))
          (flat_map Session.action tail))).
        { destruct tail as [|w tail].
          - inversion T;subst. split;[constructor|exact D].
          - change (clean u (Handoff.next (engine a) (GuardPhase.exit (Closed.status z)))) in D.
            rewrite (resume _ _ (G ltac:(discriminate))) in D |- *.
            exact (IH D _ _ (EchoHistory.advance _ _ _ _ _ _ _ _ _ _ R E V)). }
        split;[|exact (proj2 Y)]. eapply EchoHistory.complete;
          [exact J|exact A|exact I|exact B|exact V|exact (proj1 Y)].
  Qed.
  Definition starts g:=match Binary.start (file g) with Some _=>1%nat|None=>O end.
  Definition counted g (ts:list turn):=
    Handoff.count Handoff.starts Handoff.Idle (Session.schedule (file g) ts)=starts g.
  Theorem checked g q ts last:ready g -> clean q (GuardEnd.begin_at (file g)) ->
    series g true None q ts last ->
    EchoHistory.meaning g None [] (final g) ts /\ counted g ts /\
    clean last (if Session.released (file g) ts then Handoff.Ready else Handoff.Aborted).
  Proof.
    intros R Q T. destruct (link _ _ _ _ _ _ R T Q [] _ (EchoHistory.initial _ R)) as [M Z].
    destruct (publication _ _ _ _ T) as [E C]. split;[exact M|]. split;[exact C|]. rewrite <-E.
    unfold prior,GuardEnd.starts in Z. unfold Session.schedule. destruct (Binary.start (file g));exact Z.
  Qed.
End EchoSchedule.
