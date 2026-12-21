(* SPDX-License-Identifier: Apache-2.0 *)
(* Each guest interval uses the very same start state and final
   storage image as its WasmCert reduction. *)
From WAFER Require Export RelayRack.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func contexts.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations TreeBench.
Module RelayTurn.
  Import EchoHost RelayWorld RelayRack.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output TreeGuardRun.restore TreeGuardPhase.clean
    RelayScreen.start Closed.run PanelBus.edge TreeGuardLink.connected.
  Definition mode nm:=match nm:RelayWorld.key with None=>Handoff.Start1|Some _=>Handoff.Ready end.
  Definition leave (nm:RelayWorld.key) r:=match nm,r with
    | None,result_trap=>Handoff.Aborted
    | _,_=>Handoff.Ready end.
  Definition result_code r (z:Closed.result RelayBank.bank):=
    match r with result_values _=>Closed.status z=0|result_trap=>Closed.status z<>0 end.
  Lemma sign t z:RelayScreen.outcome t z -> result_code (answer t) z.
  Proof.
    intros [_ [_ O]]. unfold result_code.
    destruct (answer t), (RelayBank.raised (Closed.state z));simpl in O;
      try contradiction;intuition lia.
  Qed.
  Lemma linked a nm r z b:Session.key a=nm -> result_code r z ->
    TreeGuardLink.committed (TreeGuardSession.engine a) (board b) (Closed.status z) ->
    TreeGuardPhase.clean (board b) (leave nm r).
  Proof.
    intros A V [Q _]. unfold TreeGuardSession.engine,TreeGuardPhase.exit in Q.
    rewrite A in Q. destruct r,nm;cbn [result_code] in V;
      destruct (N.eqb_spec (Closed.status z) 0);try contradiction;exact Q.
  Qed.
  Section Layout.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context (d:nat->list TreeGuardStore.pulse).
    Local Notation physical:=(Panel.physical floor R).
    Local Notation proof:=(RelayClock.verified floor R).
    Definition pulse w g nm vs r u q l t:=
      exists a i y s z,
        let x:=Transfer w g a i y s r in
        request g nm vs a i /\
        @reduce_trans hf service (history w,live w,empty_frame,v_to_e_list vs++[AI_invoke i])
          (y,s,empty_frame,result_to_stack r) /\
        u=RelayWorld.commit w y s /\
        RelayScreen.finished x z /\
        RelayClock.operate floor R x q (d (Closed.clocks z)) z l t.
    Hypothesis fair:forall k,served k (d k).
    Theorem play w g nm vs r u q:returned proof w g nm vs r u ->
      TreeGuardPhase.clean (board q) (mode nm) ->
      exists l t,pulse w g nm vs r u q l t /\ physical q l t /\
        TreeGuardPhase.clean (board t) (leave nm r).
    Proof.
      intros [a [i [y [s [A [E [G U]]]]]]] P.
      change (RelayClock.completed floor R (Transfer w g a i y s r)) in G.
      destruct G as [z [F J]]. pose proof (proj1 (proj2 A)) as K.
      assert (B:TreeGuardPhase.clean (board q) (RelayClock.prior_mode a)).
      { unfold RelayClock.prior_mode. now rewrite K. }
      destruct (J q _ B (fair _)) as [l [t [D T]]].
      exists l,t. split.
      - exists a,i,y,s,z. exact (conj A (conj E (conj U (conj F D)))).
      - split;[exact T|]. exact (linked _ _ _ _ _ K (sign _ _ (proj2 F)) (proj2 D)).
    Qed.
    Definition dispatch w id nm vs r u x l y:=
      exists g left b right t,
        current w id=Some g /\ slots x=left++(g,b)::right /\
        pulse w g (Some nm) vs r u (select x b) l t /\
        y=save t (left++(g,board t)::right).
    Theorem select_guest w id nm vs r g u x:valid w x -> current w id=Some g ->
      returned proof w g (Some nm) vs r u ->
      exists l y,dispatch w id nm vs r u x l y /\ valid u y /\
        MacroRun.interval floor R (silicon x) (Panel.stimuli l) (Panel.dialogue l) (silicon y).
    Proof.
      intros V I T. destruct (locate _ _ _ _ V I) as [left [b [right [P Q]]]].
      destruct (play w g _ vs r u (select x b) T Q) as [l [t [A [W K]]]].
      exists l,(save t (left++(g,board t)::right)). split.
      - exists g,left,b,right,t. exact (conj I (conj P (conj A eq_refl))).
      - split;[|exact W]. destruct A as [a [j [z [s [o [_ [_ [-> _]]]]]]]].
        exact (updated w x z s left g b right t V P K).
    Qed.
  End Layout.
End RelayTurn.
