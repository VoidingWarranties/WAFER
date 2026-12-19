(* SPDX-License-Identifier: Apache-2.0 *)
(* Assemble the cold boots, starts and turns in script order. Bind
   and Read are performed by the embedding and consume no chip
   cycles. Only the selected guard and the input bank can change at
   a switch. The processor state is continuous throughout. *)
From Sable Require Export RelayLaunch.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations TreeBench.
Module RelayChain.
  Import EchoHost RelayWorld RelayRack.
  Local Open Scope N_scope.
  Local Opaque TreeGuardPhase.clean Panel.physical GateDialogue.history MacroRun.interval
    PowerModel.circuit.
  Section Chain.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context (initial:nat->BitNet.frame) (boot service_at:TreeBenchCalls.timing).
    Local Notation proof:=(RelayClock.verified floor R).
    Definition physical x l y:=MacroRun.interval floor R (silicon x)
      (Panel.stimuli l) (Panel.dialogue l) (silicon y).
    Definition segment i w a u x l y:=match a with
      | Add k xs t out=>RelayLaunch.load floor R (initial i) (boot i) (service_at i) w k xs t out u x l y
      | Call k nm vs r=>RelayTurn.dispatch floor R (service_at i) w k nm vs r u x l y
      | _=>x=y /\ l=Panel.empty end.
    Inductive trace:nat->world->list action->world->rack->Panel.log->rack->Prop:=
    | empty i w x:trace i w [] w x Panel.empty x
    | step i w a u tail v x l y k z:
        effect proof w a u -> segment i w a u x l y ->
        trace (S i) u tail v y k z -> trace i w (a::tail) v x (Panel.plus l k) z.
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis D:TreeBenchCalls.fair boot.
    Hypothesis E:TreeBenchCalls.fair service_at.
    Lemma quiet x:physical x Panel.empty x.
    Proof. exact (Panel.silence _ _ B H (select x TreeGuardRun.blank)). Qed.
    Lemma one i w a u x:effect proof w a u -> valid w x ->
      exists l y,segment i w a u x l y /\ valid u y /\ physical x l y.
    Proof.
      intros T P. destruct T as [w id xs t r u A|w id nm g K|w id nm v g K F|w id nm vs r g u K G].
      - exact (RelayLaunch.prepared_step _ _ (initial i) (boot i) (service_at i) B H
          (D i) (E i) _ _ _ _ _ _ _ P A).
      - exists Panel.empty,x. split;[now split|]. split;[|apply quiet].
        destruct P as [C M]. split;[exact C|]. intros j f Q. apply (M j f). destruct j;exact Q.
      - exists Panel.empty,x. exact (conj (conj eq_refl eq_refl) (conj P (quiet _))).
      - exact (RelayTurn.select_guest _ _ (service_at i) (E i) _ _ _ _ _ _ _ _ P K G).
    Qed.
    Theorem all w acts v:script proof w acts v ->
      forall i x,valid w x -> exists l y,trace i w acts v x l y /\ valid v y /\ physical x l y.
    Proof.
      induction 1 as [w|w a u tail v T _ IH];intros i x V.
      - exists Panel.empty,x. exact (conj (empty _ _ _) (conj V (quiet _))).
      - destruct (one i w a u x T V) as [l [y [P [Y L]]]].
        destruct (IH (S i) y Y) as [k [z [F [Z M]]]].
        exists (Panel.plus l k),z. split.
        + exact (step _ _ _ _ _ _ _ _ _ _ _ T P F).
        + exact (conj Z (MacroRun.join _ _ B H _ _ _ _ _ _ _ L M)).
    Qed.
  End Chain.
  Definition session b R e acts:=
    exists w,script (RelayClock.verified b R) (begin_with e) acts w /\
      forall init d g rho,TreeBenchCalls.fair d -> TreeBenchCalls.fair g ->
        exists l y,trace b R init d g O (begin_with e) acts w (cold rho) l y /\
          valid w y /\ physical b R (cold rho) l y.
  Theorem certified b R e acts:RouteScene.read b -> Connectivity.interpretation R ->
    RelayFees.paid acts=true -> check RelayClock.probe (begin_with e) acts=true ->
    session b R e acts.
  Proof.
    intros B H A V. destruct (RelayClock.ready _ _ B H _ _ A V) as [w W].
    exists w. split;[assumption|]. intros init d g rho D G.
    exact (all b R init d g B H D G _ _ _ W O _ (RelayRack.empty _ _)).
  Qed.
End RelayChain.
