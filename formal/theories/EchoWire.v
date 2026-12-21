(* SPDX-License-Identifier: Apache-2.0 *)
(* Arbitrary finite fair stalls in a generation that uses the host
   service. The pair of chip states is continuous across interlocks. *)
From WAFER Require Export EchoSchedule BenchCalls EchoPort.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoWire.
  Local Open Scope N_scope.
  Local Opaque GuardRun.restore GuardRun.latch GuardRun.output GuardSession.engine
    Closed.run EchoGuest.prepare EchoGuest.model GateDialogue.history PowerModel.circuit.
  Import HostModule EchoChoice Bench.
  Local Notation turn:=EchoGuest.turn.
  Local Notation h:=EchoHost.service.
  Definition performs g prev a (z:Closed.result EchoRam.model):=
    Closed.run (Protection.limited false (EchoGuest.model g)) (Closed.clocks z)
      (EchoGuest.prepare g prev a) Peripheral.Idle PhysicalState.empty=Some z.
  Inductive sequence (g:guest):bool->option EchoRam.model->list turn->Prop:=
  | stop first prev:(first=true -> Binary.start (file g)=None) -> sequence g first prev []
  | step first prev a (z:Closed.result EchoRam.model) tail:
      permits g first a -> performs g prev a z ->
      (tail<>[] -> Session.may_continue a (Closed.status z)) ->
      sequence g false (Some (Closed.state z)) tail -> sequence g first prev ((a,z)::tail).
  Definition wired g:=BenchCalls.wired h Mailbox.wrap snd Session.attach (EchoGuest.model g)
    (initial g) (code g) (file g) (imports g) (bindings g) (final g) [].
  Theorem physical g first prev ts:sequence g first prev ts -> forall d,BenchCalls.fair d ->
    forall i q,GuardPhase.clean (board q) (GuardSession.begin_at (file g) first) ->
    exists last,wired g d i prev q ts last /\ EchoSchedule.series g first prev (board q) ts (board last).
  Proof.
    intro L. induction L as [first prev N|first prev a z tail K E M F IH];intros d D i q Q.
    - exists q. split;constructor;exact N.
    - pose proof (BenchCalls.gap_ok _ _ _ _ _ _ K Q) as H.
      assert (W:Closed.run (Protection.limited (Handoff.private (GuardSession.engine a)) (EchoGuest.model g))
                  (Closed.clocks z) (EchoGuest.prepare g prev a) Peripheral.Idle PhysicalState.empty=Some z).
      { rewrite GuardSession.private. exact E. }
      destruct (Bench.run _ _ (BenchCalls.gap q a) _ _ _ _ (GuardSession.run a)
        (proj2 (proj2 (proj2 H))) W (D i _)) as [v [A G]].
      pose proof (Bench.physical _ _ _ _ _ _ (proj1 (D i _)) A) as T.
      change (GuardEnd.actual (EchoGuest.model g) (EchoGuest.prepare g prev a)
        (board (BenchCalls.active q a)) (board v) z) in T.
      rewrite BenchCalls.selected in T.
      enough (Y:exists last,wired g d (S i) (Some (Closed.state z)) v tail last /\
        EchoSchedule.series g false (Some (Closed.state z)) (board v) tail (board last)).
      { destruct Y as [last [C B]]. exists last. split.
        - econstructor;[exact H|exact A|exact G|exact C].
        - eapply EchoSchedule.invoke;[exact K|exact (BenchCalls.request a q)|exact T|exact M|exact B]. }
      destruct tail as [|r tail].
      + exists v. split;constructor;discriminate.
      + pose proof (proj1 G) as P.
        change (GuardPhase.clean (board v) (Handoff.next (GuardSession.engine a)
          (GuardPhase.exit (Closed.status z)))) in P.
        rewrite (GuardSession.resume _ _ (M ltac:(discriminate))) in P.
        exact (IH d D (S i) v P).
  Qed.
  Definition phase g prev a q ds ps u m c:=
    let start:=BenchCalls.active q a in
    GuardLink.connected (EchoPort.load g) (board start) (EchoGuest.reset g prev a) ds
      (GateDialogue.history PowerModel.circuit (chip start) ps) u m (Some c).
  Inductive live (g:guest) (d:BenchCalls.timing):nat->option EchoRam.live->state->list turn->state->Prop:=
  | idle i prev q:live g d i prev q [] q
  | execute i prev q a (z:Closed.result EchoRam.model) ps m v tail last:
      BenchCalls.interlock q a ->
      phase g prev a q (d i (Closed.clocks z)) ps (board v) m (Closed.status z) ->
      chip v=fold_left tick ps (chip (BenchCalls.active q a)) ->
      EchoRam.paired m (Closed.state z) ->
      GuardLink.committed (GuardSession.engine a) (board v) (Closed.status z) ->
      live g d (S i) (Some m) v tail last -> live g d i prev q ((a,z)::tail) last.
  Theorem implement g d i prev q ts last:HostModule.ready g -> wired g d i prev q ts last ->
    forall original,RamPort.both EchoRam.paired original prev -> live g d i original q ts last.
  Proof.
    intros R W. induction W as [i prev q|i prev q a z v rest last H P G C IH];
      intros old O;[constructor|].
    destruct P as [ps [J [_ E]]].
    destruct (EchoPort.reverse _ _ _ a _ _ _ _ _ _ R O J) as [m [T V]].
    eapply execute;[exact H|exact T|exact E|exact V|exact G|exact (IH (Some m) V)].
  Qed.
  Theorem run g ts d q:HostModule.ready g -> sequence g true None ts -> BenchCalls.fair d ->
    GuardPhase.clean (board q) (GuardEnd.begin_at (file g)) ->
    exists last,live g d O None q ts last /\
      EchoHistory.meaning g None [] (final g) ts /\ EchoSchedule.counted g ts /\
      published last (Session.released (file g) ts).
  Proof.
    intros R T D Q. destruct (physical _ _ _ _ T d D O q Q) as [last [W L]].
    destruct (EchoSchedule.checked _ _ _ _ R Q L) as [M [C V]].
    exists last. split;[exact (implement _ _ _ _ _ _ _ R W None I)|].
    split;[exact M|]. split;[exact C|]. intros j J. exact (GuardSession.published _ _ _ V J).
  Qed.
End EchoWire.
