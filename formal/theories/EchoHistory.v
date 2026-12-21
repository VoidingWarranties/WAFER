(* SPDX-License-Identifier: Apache-2.0 *)
(* Observable semantics of a generation with imports. State after
   each callback includes the full typed argument history. *)
From WAFER Require Export EchoReturn.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoHistory.
  Local Open Scope N_scope.
  Import HostModule EchoChoice EchoReady.
  Local Notation store:=EchoHost.store.
  Local Notation h:=EchoHost.service.
  Local Notation model:=EchoRam.model.
  Local Notation turn:=EchoGuest.turn.
  Local Notation log:=EchoRam.log.
  Definition before g prev (x:log) (s:store):=forall a,signature g a ->
    exists m,EchoGuest.prepare g prev a=(x,m) /\ invocation g a s m.
  Lemma initial g:ready g -> before g None [] (final g).
  Proof.
    intros R a T. exists (image (cpu g a)). exact (conj eq_refl (first _ _ R T)).
  Qed.
  Lemma advance g a (x:log) (s:store) m z y u out last:
    ready g -> signature g a -> EchoReturn.returns g a x s m z y u out last ->
    before g (Some (Closed.state z)) y u.
  Proof.
    intros R T [-> [W [P [B _]]]] b H.
    exists (Rearm.rearm (cpu g b) out (Session.args b)).
    split;[reflexivity|exact (again _ _ _ _ _ R T H P W B)].
  Qed.
  Inductive meaning (g:guest):option model->log->store->list turn->Prop:=
  | end_of_calls prev x s:meaning g prev x s []
  | failed prev x s a m z:
      EchoGuest.prepare g prev a=(x,m) -> selected g a -> invocation g a s m ->
      Closed.status z=10 -> meaning g prev x s [(a,z)]
  | complete prev x s a m z y u out last ts:
      EchoGuest.prepare g prev a=(x,m) -> selected g a -> invocation g a s m ->
      Closed.status z<>10 -> EchoReturn.returns g a x s m z y u out last ->
      meaning g (Some (Closed.state z)) y u ts -> meaning g prev x s ((a,z)::ts).
  Definition decode r m:=match r with
    | None=>[]|Some t=>[CatalogBytes.scalar t (Snapshot.data m 2 0)] end.
  Lemma observed io r x m n es out last:
    Journey.meaning (io:Peripheral.port model) true r (x,m) PhysicalState.empty n es out 0 last ->
    last=Flow.stack (decode r out).
  Proof.
    intros [[_ [[v|] [H [L G]]]]|[[K _]|[[K _]|[K _]]]];try lia;
      destruct r as [r|];try discriminate;try exact L.
    change ([typeof v]=[r]) in H. injection H as <-.
    assert (S:Snapshot.get out 2 0=Some (Linear.raw v)) by exact (proj1 (proj2 G)).
    cbn [decode]. unfold Snapshot.data. now rewrite S,EchoContract.invert.
  Qed.
  Definition exit (a:Session.request) (z:Closed.result model):=
    if Closed.status z=?0 then Flow.stack (decode (Session.result a) (snd (Closed.state z)))
    else [AI_trap].
  Definition outcomes (ts:list turn):=forallb (fun t=>Closed.status (snd t)<=?7) ts.
  Definition reduction g (x:log) (s:store) a (z:Closed.result model) (u:store):=
    selected g a /\ World.objects (cpu g a) u (snd (Closed.state z)) /\
    forall f,@reduce_trans EchoHost.hf h
      (x,s,f,Initial.begin_at (Session.args a) (addr g a))
      (fst (Closed.state z),u,f,exit a z).
  Inductive steps (g:guest):log->store->list turn->log->store->Prop:=
  | stop x s:steps g x s [] x s
  | more x s a (z:Closed.result model) u ts y v:reduction g x s a z u ->
      steps g (fst (Closed.state z)) u ts y v -> steps g x s ((a,z)::ts) y v.
  Theorem calls g prev x s ts:meaning g prev x s ts -> outcomes ts=true ->
    exists y v,steps g x s ts y v.
  Proof.
    intro H. induction H as [prev x s|prev x s a m z D K I B|
      prev x s a m z y u out last ts D K I N V C IH].
    - intro. exists x,s. constructor.
    - cbn [outcomes forallb snd]. rewrite B. discriminate.
    - unfold outcomes in *. cbn [forallb snd]. rewrite andb_true_iff,N.leb_le. intros [B P].
      destruct (IH P) as [w [t R]]. exists w,t. eapply more with (u:=u).
      + split;[exact K|]. destruct V as [A [O [_ [_ [Y [_ Z]]]]]].
        unfold exit. change (@Closed.state model z=(y,out)) in A. rewrite A. cbn [Mailbox.wrap fst snd]. split;[exact O|]. intro f.
        specialize (Z f). destruct (N.eqb_spec (@Closed.status model z) 0) as [J|J].
        * change (Closed.status z=0) in J. rewrite J in Y. rewrite <- (observed _ _ _ _ _ _ _ _ Y). exact Z.
        * change (Closed.status z<>0) in J. change (Closed.status z<=7) in B.
          rewrite (Invocation.trapped _ _ _ _ _ _ _ (Closed.status z) _ ltac:(lia) Y) in Z. exact Z.
      + pose proof (proj1 V) as J. change (@Closed.state model z=(y,out)) in J. now rewrite J.
  Qed.
End EchoHistory.
