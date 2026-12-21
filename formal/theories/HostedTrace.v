(* SPDX-License-Identifier: Apache-2.0 *)
(* Controller state and physical storage survive from one turn
   to the next. Every completed turn includes all prior effects
   and an actual Wasm reduction prefix, including at a resource stop. *)
From WAFER Require Export HostedExecute TreeBenchCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedTrace.
  Local Open Scope N_scope.
  Import HostedEntry HostedState HostedGuard.
  Local Opaque GateDialogue.history TreeGuardEnd.actual TreeGuardSession.initialize
    TreeGuardRun.latch TreeGuardRun.output.
  Section Client.
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation mem:=(X*Snapshot.store)%type.
    Local Notation response:=(Closed.result mem).
    Local Notation turn:=(Session.request*response)%type.
    Context (run:Mailbox.handler X) (initial:X).
    Local Notation io:=(device g h run).
    Local Notation load:=(prepare g h initial).
    Definition before prev (x:X) (s:store):=previous prev /\
      forall a,valid g a -> exists m,load prev a=(x,m) /\ invocation g a s m.
    Definition applies a x s m:=Invocation.result h Mailbox.wrap true (cpu g a)
      (Session.result a) io x s m (Session.args a) (addr g a).
    Inductive history:option mem->X->store->list turn->X->store->Prop:=
    | stop prev x s:history prev x s [] x s
    | step prev x s m a z y u out last ts w r:
        load prev a=(x,m) -> selected g a -> invocation g a s m ->
        applies a x s m z y u out last ->
        history (Some (Closed.state z)) y u ts w r ->
        history prev x s ((a,z)::ts) w r.
    Definition allowed (t:turn):=let c:=Closed.status (snd t) in
      c<=7 \/ c=9 \/ c=10.
    Theorem codes prev x s ts w r:history prev x s ts w r -> Forall allowed ts.
    Proof.
      intro A. induction A;[constructor|]. constructor;[|exact IHA].
      destruct H2 as [_ [_ [_ [_ [J _]]]]].
      change (Closed.status z<=7 \/ Closed.status z=9 \/ Closed.status z=10).
      destruct J as [[D _]|[[D _]|[[D _]|[D _]]]];lia.
    Qed.
    Hypothesis R:ready g.
    Theorem start:before None initial (final g).
    Proof.
      split;[exact I|]. intros a T. eexists. split;[reflexivity|exact (HostedState.first g a R T)].
    Qed.
    Lemma pending prev x s a m:before prev x s -> valid g a ->
      load prev a=(x,m) -> invocation g a s m -> GuestAccess.intact m.
    Proof.
      intros [D _] T E V. pose proof (HostedGuard.scope g h initial _ _ R T D) as Y.
      rewrite E in Y. split;[exact Y|].
      destruct (header _ _ _ _ V) as [k [n [top H]]]. exists n,top. exact (Launch.limit _ _ _ _ _ H).
    Qed.
    Lemma advance a x s m z y u out last:valid g a ->
      GuestAccess.scoped (snd (Closed.state z)) -> applies a x s m z y u out last ->
      before (Some (Closed.state z)) y u.
    Proof.
      intros T K [E [O [P [B _]]]]. split;[exact K|].
      intros b W. rewrite E. exists (Rearm.rearm (cpu g b) out (Session.args b)).
      split;[reflexivity|exact (HostedState.again g a b u out R T W P O B)].
    Qed.
    Context (trap:External.reports X).
    Hypothesis K:service g h run trap.
    Hypothesis M:remains run.
    Theorem finish first prev x s a q l p r v z:
      before prev x s -> accept g first a ->
      TreeGuardPhase.clean q (TreeGuardSession.begin_at (file g) first) ->
      TreeGuardSession.request a l p r ->
      TreeGuardEnd.actual io (load prev a) (TreeGuardSession.initialize a q l p r) v z ->
      TreeGuardLink.committed (TreeGuardSession.engine a) v (Closed.status z) /\
      exists m y u out last,load prev a=(x,m) /\ selected g a /\ invocation g a s m /\
        applies a x s m z y u out last /\ before (Some (Closed.state z)) y u.
    Proof.
      intros A W Q L C. destruct (resolved g first a R W) as [T Y].
      destruct (proj2 A a T) as [m [J I]]. rewrite J in C.
      pose proof (HostedExecute.productive g h run trap R K a x s m T I) as P.
      destruct (TreeGuardEnd.finish _ _ _ _ (TreeGuardSession.run a)
        (TreeGuardSession.launch _ _ _ _ _ _ _ _ _ W Q L) P _ _ C) as [F D].
      split;[exact D|]. rewrite TreeGuardSession.private in F.
      pose proof (TreeGuardSystem.implements _ _ _ _ (TreeGuardSystem.connection _ false _ P) F) as B.
      destruct (HostedExecute.checked g h run trap R K a x s m z M T I
        (pending _ _ _ _ _ A T J I) B) as [S0 [y [u [out [last Z]]]]].
      exists m,y,u,out,last. exact (conj J (conj Y (conj I (conj Z (advance _ _ _ _ _ _ _ _ _ T S0 Z))))).
    Qed.
  End Client.
End HostedTrace.
