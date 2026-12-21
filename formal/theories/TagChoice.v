(* SPDX-License-Identifier: Apache-2.0 *)
(* Interpret the command side of Runner, including its publication
   transition, the absence of results on traps and the callback log. *)
From WAFER Require Export TagProof.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module TagChoice.
  Local Open Scope N_scope.
  Local Opaque EchoGuest.reset EchoGuest.device EchoStation.value Entry.request.
  Import Tagged.
  Local Notation first:=EchoStation.first.
  Definition admit g:=Runner.map2 Runner.Hosted (Some (EchoStation.admit g)).
  Definition initial g:=Runner.Hosted (fst (EchoStation.admit g)).
  Definition opens g (prev:option EchoRam.live):=
    match prev with
    | None=>Runner.current (initial g)=Runner.Active /\ Runner.publish (initial g)=Some (idle g None)
    | Some _=>True end.
  Definition permits g prev cmd a:=
    match cmd:EchoChoice.command with
    | None=>prev=None /\ Entry.start (HostModule.file g)=Some a /\
       initial g=starting g (EchoGuest.reset g None a)
    | Some (k,vs)=>opens g prev /\
       Runner.invoke (idle g prev) k vs=Some (running g a (EchoGuest.reset g prev a))
    end.
  Lemma publication g prev:opens g prev <-> EchoChoice.mandatory g (first prev)=None.
  Proof.
    unfold opens,EchoChoice.mandatory,initial,EchoStation.admit.
    destruct prev as [m|];[now split|]. cbn [first]. destruct (Entry.start _) as [a|].
    - split;[intros [J _];discriminate|discriminate].
    - now repeat split.
  Qed.
  Lemma launch g prev cmd a:permits g prev cmd a <->
    EchoChoice.choose g (first prev) cmd=Some a.
  Proof.
    destruct cmd as [[k vs]|];unfold permits.
    - rewrite publication.
      cbn [idle Runner.invoke EchoStation.invoke]. unfold running.
      change (EchoChoice.choose (EchoPort.guest (EchoPort.configure g)) (first prev) (Some (k,vs)))
        with (EchoChoice.choose g (first prev) (Some (k,vs))).
      destruct (EchoChoice.choose _ _ _) as [x|] eqn:E.
      + split.
        * intros [_ V]. injection V as K _. now subst.
        * intro K. injection K as ->. split;[|reflexivity].
          unfold EchoChoice.choose in E. now destruct (EchoChoice.mandatory _ _).
      + split;[intros [_ F]|intro F];discriminate.
    - split.
      + intros [-> [J _]]. unfold EchoChoice.choose,EchoChoice.mandatory. now rewrite J.
      + destruct prev;[discriminate|]. unfold EchoChoice.choose,EchoChoice.mandatory.
        cbn [first]. unfold initial,EchoStation.admit.
        destruct (Entry.start _) as [x|];[|discriminate]. intro E. injection E as ->. now repeat split.
  Qed.
  Definition next g a m c:=
    let terminal:=active g a m in
    match Session.key a with
    | None=>if c=?0 then Runner.publish terminal else None
    | Some _=>option_map fst (Runner.returned terminal c) end.
  Lemma again g a m c:next g a m c=Some (idle g (Some m)) <-> Session.may_continue a c.
  Proof.
    unfold next,Session.may_continue,active. destruct (Session.key a) as [k|].
    - cbn [running Runner.returned EchoStation.returned Runner.map2 option_map fst snd].
      destruct (N.eqb_spec c 10) as [->|H].
      + split;[discriminate|intros [F _];contradiction].
      + split;[intros _;split;[assumption|discriminate]|intros _;reflexivity].
    - destruct (N.eqb_spec c 0) as [->|H].
      + split;[intros _;split;[lia|now intros]|intros _;reflexivity].
      + split;[discriminate|intros [_ F];now specialize (F eq_refl)].
  Qed.
  Definition answer g a m c:=
    let terminal:=active g a m in
    match Runner.returned terminal c with Some (_,x)=>x|None=>None end.
  Definition observe g a m c k:=
    EchoCheck.Seen (EchoChoice.key a) k c (answer g a m c) (Runner.history (active g a m)).
  Lemma visible g prev cmd a (m:EchoRam.live) (z:Closed.result EchoRam.model) k:
    permits g prev cmd a -> EchoRam.paired m (Closed.state z) ->
    k=N.of_nat (Closed.clocks z) -> observe g a m (Closed.status z) k=EchoCheck.output (a,z).
  Proof.
    intros U P ->. unfold observe,EchoCheck.output. cbn [fst snd].
    pose proof (proj1 P) as H.
    destruct (Closed.state z) as [y j] eqn:Q.
    pose proof (EchoStation.result a _ _ _ P) as R.
    pose proof (proj1 (EchoChoice.allowed _ _ _ _ (proj1 (launch _ _ _ _) U))) as [_ E].
    unfold active,answer,Runner.history. unfold active.
    destruct (Session.key a) eqn:A.
    - cbn [running EchoStation.log Runner.returned EchoStation.returned Runner.map2 option_map fst snd].
      rewrite R,H. reflexivity.
    - destruct (first prev);[|contradiction]. destruct E as [_ [_ T]].
      cbn [starting EchoStation.log Runner.returned EchoStation.returned Runner.map2 option_map fst snd].
      rewrite T,H. now destruct (Closed.status z=?0).
  Qed.
End TagChoice.
