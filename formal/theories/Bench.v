(* SPDX-License-Identifier: Apache-2.0 *)
(* Keep both physical states across all reset gaps. Even on a held
   edge the command frame includes the actual gate outputs. *)
From Sable Require Export GuardSession BootReplay.
From Coq Require Import NArith Bool List Lia.
Import ListNotations.
Module Bench.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit Sequential.stream Sequential.tick Sequential.pins
    GuardRun.latch GuardRun.restore GuardRun.output GuardEvents.trace.
  Record state := State {chip:Valuation.t; board:BitNet.frame}.
  Definition tick:=Sequential.tick PowerModel.circuit.
  Definition reset s:=tick (chip s) GuardBus.reset.
  Definition sample s:=
    GateDialogue.decode (Boundary.view (reset s)++Sequential.pins PowerModel.circuit (chip s) GuardBus.reset).
  Inductive command:=Cold|Wait|Admit (start:bool)|Deny|Launch.
  Definition pins s cmd :=
    let w:=sample s in let x:=fst (fst w) in let f:=snd (fst w) in
    let push cold sealed prep ok start req:=GuardBus.supply true
      (GuardMode.Pins cold sealed prep ok start req x f (GuardPort.Pins false false 0)) in
    match cmd with
    | Cold=>push false false false false false false
    | Wait=>push true true false false false false
    | Admit start=>push true true true true start false
    | Deny=>push true true true false false false
    | Launch=>push true true false false false true end.
  Definition pause s c:=State (reset s) (GuardRun.latch (board s) (pins s c)).
  Definition held s c:=GuardPhase.held (board s) (pins s c).
  Definition ready s:=GuardPhase.ready (pins s Wait).
  Lemma awake s:ready s.
  Proof. reflexivity. Qed.
  Lemma linked s c:held s c ->
    let p:=GuardBus.reply (GuardRun.output (board s) (pins s c)) in
    p=GuardBus.reset /\ chip (pause s c)=tick (chip s) p /\
    GateDialogue.history PowerModel.circuit (chip s) [p]=[(p,sample s)].
  Proof. intros [H _] p. unfold p. rewrite H. now repeat split. Qed.
  Definition cold s:=pause s Cold.
  Definition seal s:=pause (cold s) Wait.
  Definition stage s:=pause (seal s) Wait.
  Definition armed s:=pause (stage s) Wait.
  Definition started s:=held s Cold /\ held (cold s) Wait /\ held (seal s) Wait /\
      held (stage s) Wait /\ GuardPhase.clean (board (armed s)) Handoff.Boot.
  Theorem boot s:started s.
  Proof.
    exact (GuardPhase.boot (board s) (pins s Cold) (pins (cold s) Wait)
      (pins (seal s) Wait) (pins (stage s) Wait) eq_refl (awake _) (awake _) (awake _)).
  Qed.
  Definition served k es:=Forall GuardStore.bounded es /\
    (k<=GuardTrace.turns (map GuardStore.noise es))%nat.
  Definition response:=GuardStore.Pulse true false false false false (GuardPort.Pins true false 0).
  Definition steady k:=repeat response k.
  Lemma available k:served k (steady k).
  Proof.
    split.
    - apply Forall_forall. intros e H. unfold steady in H. apply repeat_spec in H. subst e.
      reflexivity.
    - unfold steady,GuardTrace.turns. rewrite map_repeat.
      enough (H:filter GuardPort.ready (repeat (GuardStore.noise response) k)=repeat (GuardStore.noise response) k)
        by now rewrite H,repeat_length. induction k;[reflexivity|]. cbn [repeat filter]. now rewrite IHk.
  Qed.
  Section Phase.
    Context {Y:Type} (io:Peripheral.port Y) (m:Y).
    Local Notation result:=(Closed.result Y).
    Definition play s es (z:result) u:=
      exists ps,let hs:=GateDialogue.history PowerModel.circuit (chip s) ps in
        GuardLink.connected io (board s) m es hs (board u) (Closed.state z) (Some (Closed.status z)) /\
        GuardEvents.trace io (board s) m es hs=Some z /\ chip u=fold_left tick ps (chip s).
    Theorem run s t k z es:
      GuardPhase.executing t=true ->
      GuardPhase.clean (board (pause s Wait)) t ->
      Closed.run (Protection.limited (Handoff.private t) io) k m Peripheral.Idle PhysicalState.empty=Some z ->
      served k es -> exists u,play (pause s Wait) es z u /\
        GuardLink.committed t (board u) (Closed.status z).
    Proof.
      intros V D E [Q K].
      destruct (GuardEnd.execute io m _ t V D k z E (chip s) es Q K)
        as [ps [w [J [H C]]]].
      exists (State (fold_left tick ps (reset s)) w). split;[|exact C].
      exists ps. exact (conj J (conj H eq_refl)).
    Qed.
    Lemma physical s es z u:
      Forall GuardStore.bounded es -> play (pause s Wait) es z u ->
      GuardEnd.actual io m (board (pause s Wait)) (board u) z.
    Proof.
      intros Q [ps [V [T _]]]. exists (chip s),es,ps. exact (conj Q (conj V T)).
    Qed.
  End Phase.
  Definition port xs n ys:=Driver.local_port (BootReplay.launch xs n ys).
  Definition input xs n ys:=World.image (BootReplay.launch xs n ys).
  Definition loaded s es xs n ys z u:=
    started s /\ play (port xs n ys) (input xs n ys) (armed s) es z u /\
      GuardLink.committed Handoff.Boot (board u) (Closed.status z).
  Local Opaque BootSeed.file BootLaunch.machine.
  Theorem loader xs n ys k z:BootReplay.finished xs n ys k z ->
    forall s es,served (N.to_nat k) es -> exists u,loaded s es xs n ys z u.
  Proof.
    intros [R _] s es S0. pose proof (boot s) as J.
    destruct J as [A [B [C [D V]]]].
    destruct (run (port xs n ys) (input xs n ys) (stage s) Handoff.Boot _ _ _ eq_refl V R S0)
      as [u G]. exists u. exact (conj (boot s) G).
  Qed.
  Lemma actual s es xs n ys z u:Forall GuardStore.bounded es -> loaded s es xs n ys z u ->
    GuardEnd.actual (port xs n ys) (input xs n ys) (board (armed s)) (board u) z.
  Proof. intros Q [_ [H _]]. exact (physical _ _ (stage s) _ _ _ Q H). Qed.
  Definition refused u:=pause u Deny.
  Definition published s v:=
    forall p,GuardPhase.ready p -> nth 14 (GuardRun.output (board s) p) false=v /\
      nth 16 (GuardRun.output (board s) p) false=negb v.
  Lemma denial s es xs n ys z u:loaded s es xs n ys z u ->
    held u Deny /\ GuardPhase.clean (board (refused u)) Handoff.Aborted /\ published (refused u) false.
  Proof.
    intros [_ [_ V]]. destruct (GuardEnd.reject _ _ (pins u Deny) V eq_refl eq_refl eq_refl)
      as [F K]. split;[exact F|]. split;[exact K|].
    intros p W. exact (GuardSession.published _ false p K W).
  Qed.
  Definition approved u b:=pause u (Admit (GuardEnd.starts b)).
  Lemma allowed u b:GuardEnd.authorized b (pins u (Admit (GuardEnd.starts b))).
  Proof. now repeat split. Qed.
  Theorem checked xs n ys:
    BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
    BootLaunch.launched BootSeed.file xs n ys.
  Proof.
    intros X N Y. destruct BootSeed.verified as [ts Q]. exact (BootLaunch.run _ _ _ _ _ Q X N Y).
  Qed.
  Lemma semantics xs n ys s es z u p:
    BootMemory.blob xs -> BootMemory.blob ys -> BootLaunch.launched BootSeed.file xs n ys ->
    Forall GuardStore.bounded es -> loaded s es xs n ys z u ->
    Publication.verdict xs n ys z=Some p ->
    GateBoot.saved BootSeed.file xs n ys z /\ Publication.observed BootSeed.file xs n ys z.
  Proof.
    intros X Y A Q H W. pose proof (actual _ _ _ _ _ _ _ Q H) as L.
    destruct H as [[_ [_ [_ [_ D]]]] _].
    pose proof (BootLaunch.ready _ _ _ _ A) as T.
    pose proof (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _ T) as U.
    pose proof (proj1 (GuardEnd.finish _ _ _ Handoff.Boot eq_refl D U _ _ L)) as C.
    pose proof (GuardSystem.implements _ _ _ _ (GuardSystem.connection _ true _ U) C) as K.
    split;[exact (GateBoot.inputs _ _ _ _ _ X Y A K)|].
    pose proof (GateBoot.accepted _ _ _ _ _ W). exact (GateBoot.valid _ _ _ _ _ A K ltac:(lia)).
  Qed.
End Bench.
