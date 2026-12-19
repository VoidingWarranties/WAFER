(* SPDX-License-Identifier: Apache-2.0 *)
(* Preserve the reductions and shared store even when a finite
   invocation ends at a capacity boundary. A resource stop carries
   a witness of the full stack, not a fabricated Wasm trap. *)
From Sable Require Export GuestService EchoHistory.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module GuestEffects.
  Local Open Scope N_scope.
  Import HostModule EchoChoice EchoReady.
  Local Notation store:=EchoHost.store.
  Local Notation h:=EchoHost.service.
  Local Notation model:=EchoRam.model.
  Local Notation turn:=EchoGuest.turn.
  Local Notation log:=EchoRam.log.
  Definition outcome g (x:log) (s:store) m a (z:Closed.result model) (u:store):=
    let reduces:=fun last=>forall f,@reduce_trans EchoHost.hf h
      (x,s,f,Initial.begin_at (Session.args a) (addr g a))
      (fst (Closed.state z),u,f,last) in
    World.objects (cpu g a) u (snd (Closed.state z)) /\
    ((Closed.status z<=7 /\ reduces (EchoHistory.exit a z)) \/
     (Closed.status z=9 /\ Journey.used (EchoGuest.model g) (x,m) PhysicalState.empty (Closed.clocks z)
       /\ exists last,reduces last)).
  Inductive history (g:guest):option model->log->store->list turn->log->store->Prop:=
  | stop prev x s:history g prev x s [] x s
  | step prev x s m a (z:Closed.result model) u ts y v:
      EchoGuest.prepare g prev a=(x,m) -> selected g a -> invocation g a s m ->
      outcome g x s m a z u ->
      history g (Some (Closed.state z)) (fst (Closed.state z)) u ts y v ->
      history g prev x s ((a,z)::ts) y v.
  Lemma result g a x s m z y u out last:Closed.status z<>10 ->
    EchoReturn.returns g a x s m z y u out last -> outcome g x s m a z u.
  Proof.
    intros N [A [O [_ [_ [Y [_ Z]]]]]].
    unfold outcome,EchoHistory.exit. change (@Closed.state model z=(y,out)) in A.
    rewrite A. cbn [fst snd]. split;[exact O|].
    destruct (N.eqb_spec (@Closed.status model z) 0) as [J|J].
    - left. split;[now rewrite J|]. change (Closed.status z=0) in J. rewrite J in Y.
      rewrite <-(EchoHistory.observed _ _ _ _ _ _ _ _ Y). exact Z.
    - destruct Y as [[H _]|[[H ->]|[[H P]|[H _]]]].
      + contradiction.
      + left. exact (conj (proj2 H) Z).
      + right. split;[exact H|]. split;[exact P|]. now exists last.
      + contradiction.
  Qed.
  Definition valid (z:Closed.result model):=Closed.status z<=7 \/ Closed.status z=9.
  Theorem codes g prev x s ts y u:history g prev x s ts y u ->
    Forall (fun t=>valid (snd t)) ts.
  Proof.
    intro T. induction T;[constructor|]. constructor;[|exact IHT].
    destruct H2 as [_ [[L _]|[L _]]];[now left|now right].
  Qed.
End GuestEffects.
