(* SPDX-License-Identifier: Apache-2.0 *)
(* A candidate gets a fresh external guard context. Cold reset applies
   to its arbitrary initial bits. A failed validation or a trapping
   start leaves all earlier contexts selectable. Trapping start can
   still modify the store seen by those earlier guests. *)
From Sable Require Export RelayTurn.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations TreeBench.
Module RelayLaunch.
  Import EchoHost RelayWorld RelayRack.
  Local Open Scope N_scope.
  Local Opaque TreeGuardPhase.clean TreeGuardRun.latch TreeGuardRun.output
    PowerModel.circuit GateDialogue.history.
  Definition fresh (st:option nat):=match st with
    | None=>Handoff.Ready|Some _=>Handoff.Start1 end.
  Lemma start b is es vs s i ex st:
    RelayGate.aligned (Install.Success b is es vs (s,i,ex,st))=true ->
    RelayClock.phase (Install.Success b is es vs (s,i,ex,st))=fresh st.
  Proof.
    unfold RelayGate.aligned,RelayClock.phase,TreeGuardEnd.begin_at,TreeGuardEnd.starts.
    destruct st,(Binary.start b);try discriminate;reflexivity.
  Qed.
  Definition denied why out:=
    (why=Install.Unlinked /\ out=Missing) \/ (why=Install.Segment /\ out=Segment) \/
    (why=Install.Invalid /\ out=Invalid).
  Section Layout.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context (initial:BitNet.frame) (d e:nat->list TreeGuardStore.pulse).
    Local Notation proof:=(RelayClock.verified floor R).
    Local Notation turn:=(RelayTurn.pulse floor R e).
    Local Notation physical:=(Panel.physical floor R).
    Local Notation interval:=(MacroRun.interval floor R).
    Definition finish w g id (st:option nat) out u q gs l r:=
      match st,out with
      | None,Published=>u=publish w id g /\ l=Panel.empty /\ r=publish_slot q g gs
      | Some _,Published=>exists v t,turn w g None [] (result_values []) v q l t /\
          u=publish v id g /\ r=publish_slot t g gs
      | Some _,Stopped=>exists t,turn w g None [] result_trap u q l t /\
          TreeGuardPhase.clean (board t) Handoff.Aborted /\ r=save t gs
      | _,_=>False end.
    Definition close w xs id v out u q gs l r:=match v:@Install.status hf with
      | Install.Failed why=>denied why out /\ u=w /\ l=Panel.empty /\ r=save q gs
      | Install.Success b is es vs (s,i,ex,st)=>
        finish (RelayWorld.commit w (history w) s) (Guest xs b is es vs i ex)
          id st out u q gs l r end.
    Definition load w id xs t out u x l r:=
      exists v h q k,
        attempt proof w xs t v /\
        RelayClock.install floor R w xs t v (select x initial) (d (RelayClock.fee t)) h q /\
        close w xs id v out u q (slots x) k r /\ l=Panel.plus h k.
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Hypothesis D:forall k,served k (d k).
    Hypothesis E:forall k,served k (e k).
    Lemma entered w g id st out u q x:
      valid w x -> opened proof w g id st out u ->
      TreeGuardPhase.clean (board q) (fresh st) ->
      exists l r,finish w g id st out u q (slots x) l r /\ valid u r /\
        interval (chip q) (Panel.stimuli l) (Panel.dialogue l) (silicon r).
    Proof.
      intros V A C. destruct st as [j|],out;cbn [opened] in A;try contradiction.
      - destruct A as [v [T ->]].
        destruct (RelayTurn.play _ _ e E _ _ _ _ _ _ q T C) as [l [z [P [Y G]]]].
        exists l,(publish_slot z g (slots x)). split.
        + exists v,z. exact (conj P (conj eq_refl eq_refl)).
        + split;[|exact Y]. destruct P as [a [i [y [s [m [_ [_ [-> _]]]]]]]].
          exact (inserted _ x z _ _ (same w y s x V) G).
      - destruct (RelayTurn.play _ _ e E _ _ _ _ _ _ q A C) as [l [z [P [Y G]]]].
        exists l,(save z (slots x)). split.
        + exists z. exact (conj P (conj G eq_refl)).
        + split;[|exact Y]. destruct P as [a [i [y [s [m [_ [_ [-> _]]]]]]]].
          exact (saved _ x z (same w y s x V)).
      - subst u. exists Panel.empty,(publish_slot q g (slots x)).
        exact (conj (conj eq_refl (conj eq_refl eq_refl))
          (conj (inserted _ _ _ _ _ V C) (Panel.silence _ _ B H q))).
    Qed.
    Lemma prepared_step w id xs t out u x:
      valid w x -> prepared proof w id xs t out u ->
      exists l r,load w id xs t out u x l r /\ valid u r /\
        interval (silicon x) (Panel.stimuli l) (Panel.dialogue l) (silicon r).
    Proof.
      intros V [[why [A [-> K]]]|[b [is [es [vs [s [i [ex [st [A O]]]]]]]]]].
      - pose proof (proj2 A) as G.
        change (RelayClock.approval floor R w xs t (Install.Failed why)) in G.
        destruct (proj2 (proj2 (proj2 G)) (select x initial) _ (D _))
          as [l [q [W [M _]]]].
        exists (Panel.plus l Panel.empty),(save q (slots x)). split.
        + exists (Install.Failed why),l,q,Panel.empty.
          exact (conj A (conj W (conj (conj K (conj eq_refl (conj eq_refl eq_refl))) eq_refl))).
        + split;[exact (saved _ _ _ V)|].
          exact (Panel.join _ _ B H _ _ _ _ _ M (Panel.silence _ _ B H q)).
      - pose proof (proj2 A) as G.
        change (RelayClock.approval floor R w xs t (Install.Success b is es vs (s,i,ex,st))) in G.
        destruct (proj2 (proj2 (proj2 G)) (select x initial) _ (D _))
          as [l [q [W [M C]]]].
        rewrite (start _ _ _ _ _ _ _ _ (proj1 (proj1 G))) in C.
        destruct (entered _ _ _ _ _ _ _ x (same _ _ _ _ V) O C) as [k [r [J [P T]]]].
        exists (Panel.plus l k),r. split.
        + exists (Install.Success b is es vs (s,i,ex,st)),l,q,k.
          exact (conj A (conj W (conj J eq_refl))).
        + split;[exact P|]. exact (MacroRun.join _ _ B H _ _ _ _ _ _ _ M T).
    Qed.
  End Layout.
End RelayLaunch.
