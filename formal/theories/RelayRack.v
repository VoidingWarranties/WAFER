(* SPDX-License-Identifier: Apache-2.0 *)
(* Multiplex a single macro across independently clock-enabled guard
   contexts. One fresh guard is supplied for each candidate and is
   always reset. Only a published module gets a slot. A selected slot
   is written back after each call. No command can manufacture a
   ready context or change an inactive slot. *)
From Sable Require Export RelayClock.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations TreeBench.
Module RelayRack.
  Import EchoHost RelayWorld.
  Local Open Scope N_scope.
  Definition guards:=list (guest*BitNet.frame).
  Record rack:=Rack {silicon:Valuation.t; slots:guards}.
  Definition cold rho:=Rack rho [].
  Definition select r b:=State (silicon r) b.
  Definition save q regs:=Rack (chip q) regs.
  Definition publish_slot q g regs:=save q ((g,board q)::regs).
  Definition parked (gs:guards):=Forall (fun x=>TreeGuardPhase.clean (snd x) Handoff.Ready) gs.
  Definition valid w r:=parked (slots r) /\
    forall id g,current w id=Some g -> In g (map fst (slots r)).
  Lemma empty e rho:valid (begin_with e) (cold rho).
  Proof. split;[constructor|]. intros [id|] g;discriminate. Qed.
  Lemma inserted w r q k g:valid w r -> TreeGuardPhase.clean (board q) Handoff.Ready ->
    valid (publish w k g) (publish_slot q g (slots r)).
  Proof.
    intros [A V] G. split;[constructor;assumption|].
    intros [id|] f;cbn [current publish active names publish_slot slots save map fst].
    - destruct k as [j|];cbn [named].
      + destruct (Mvp.names_equal id j);[injection 1 as ->;now left|].
        intro E. right. exact (V (Some id) f E).
      + intro E. right. exact (V (Some id) f E).
    - injection 1 as ->;now left.
  Qed.
  Lemma locate w r id g:valid w r -> current w id=Some g ->
    exists left b right,slots r=left++(g,b)::right /\ TreeGuardPhase.clean b Handoff.Ready.
  Proof.
    intros [P V] E. pose proof (V id g E) as I.
    apply in_map_iff in I as [[f b] [A J]]. cbn [fst] in A. subst f.
    pose proof (proj1 (Forall_forall _ _) P _ J) as G.
    apply in_split in J as [prefix [suffix D]]. exists prefix,b,suffix. now split.
  Qed.
  Lemma updated w r x u left g b right q:valid w r ->
    slots r=left++(g,b)::right -> TreeGuardPhase.clean (board q) Handoff.Ready ->
    valid (RelayWorld.commit w x u) (save q (left++(g,board q)::right)).
  Proof.
    intros [P V] E K. rewrite E in P,V.
    apply Forall_app in P as [L C]. inversion C;subst. split.
    - cbn [save slots]. apply Forall_app. split;[assumption|]. now constructor.
    - intros id a A. specialize (V id a).
      cbn [save slots]. rewrite map_app in V|-*. apply V.
      destruct id;exact A.
  Qed.
  Lemma saved w r q:valid w r -> valid w (save q (slots r)).
  Proof. trivial. Qed.
  Lemma same w x s r:valid w r -> valid (RelayWorld.commit w x s) r.
  Proof. intros [P V]. split;[exact P|]. intros id g E. apply (V id g). destruct id;exact E. Qed.
End RelayRack.
