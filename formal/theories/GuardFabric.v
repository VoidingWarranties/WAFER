(* SPDX-License-Identifier: Apache-2.0 *)
(* Totality and trace refinement for an arbitrary schedule. Both the
   core and guard operate on their concrete circuit states. *)
From Sable Require Export GuardLink.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardFabric.
  Local Open Scope N_scope.
  Local Opaque GuardStore.back GuardStore.update GuardStore.store GuardStore.serve.
  Local Opaque GuardRun.latch GuardRun.restore GuardRun.output.
  Local Opaque Sequential.tick Sequential.stream GuardLink.connected GateDialogue.history.
  Section Engine.
    Context {X:Type} (io:Peripheral.port X) (t:Handoff.phase) (m:X) (q:frame)
      (c:Powered.program) (rho:Valuation.t) (reset:Processor.inputs) (es:list GuardStore.pulse).
    Local Notation h:=(GateDialogue.history c (Sequential.tick c rho reset)).
    Local Notation ds:=(map GuardStore.noise es).
    Definition circuit ps u a code:=GuardLink.connected io q m es (h ps) u a code.
    Definition protocol ps out:=GuardTrace.wired io (Handoff.private t) GuardPort.zero m ds (h ps) out.
    Hypothesis G:Sequential.low_fixed c=true.
    Hypothesis E:Sequential.correctness c.
    Hypothesis Z:Bits.single (reset RstN)=false.
    Lemma unique ps u a code rs v b y:
      circuit ps u a code -> circuit rs v b y -> ps=rs /\ u=v /\ a=b /\ code=y.
    Proof.
      unfold circuit. rewrite !(GateDialogue.reset _ _ _ _ G E Z). apply GuardLink.deterministic.
    Qed.
    Hypothesis V:GuardPhase.executing t=true.
    Hypothesis D:GuardPhase.clean q t.
    Hypothesis B:Forall GuardStore.bounded es.
    Theorem construct ps out:protocol ps out -> out<>GuardTrace.Broken ->
      exists u a code,circuit ps u a code /\ GuardLink.result t u a code out.
    Proof.
      intros W N. apply (GuardLink.implement _ _ V _ _ _ _ _ W N);[|exact D|exact B|reflexivity].
      rewrite (GateDialogue.reset _ _ _ _ G E Z). apply GuardStore.history.
    Qed.
    Theorem exact k z:
      Closed.run (Protection.limited (Handoff.private t) io) k m Peripheral.Idle PhysicalState.empty=Some z ->
      (k<=GuardTrace.turns ds)%nat ->
      exists ps u,circuit ps u (Closed.state z) (Some (Closed.status z)) /\
        protocol ps (GuardTrace.Complete z) /\ GuardLink.committed t u (Closed.status z).
    Proof.
      intros K N.
      destruct (proj1 (GuardTrace.no_deadlock io (Handoff.private t) _ rho _ _ _ _ ds G E Z K N)) as [ps J].
      destruct (construct _ _ J ltac:(discriminate)) as [u [a [code [C [-> [-> R0]]]]]].
      exists ps,u. exact (conj C (conj J R0)).
    Qed.
    Hypothesis productive:Restriction.productive io m Peripheral.Idle PhysicalState.empty.
    Theorem behavior :
      (exists ps u a code,circuit ps u a code) /\
      forall ps u a code,circuit ps u a code ->
      exists out,protocol ps out /\ GuardLink.result t u a code out /\
        GuardTrace.means io (Handoff.private t) m Peripheral.Idle (h ps) out.
    Proof.
      destruct (GuardTrace.powered io (Handoff.private t) _ rho _ _ G E Z productive) as [I C].
      destruct (I ds) as [ps [out W]]. pose proof (C _ _ _ W) as Y.
      assert (N:out<>GuardTrace.Broken) by (intros J;rewrite J in Y;exact Y).
      destruct (construct _ _ W N) as [u [a [code [K F]]]].
      split;[exists ps,u,a,code;exact K|].
      intros rs v b x H0. destruct (unique _ _ _ _ _ _ _ _ H0 K) as [-> [-> [-> ->]]].
      exists out. exact (conj W (conj F Y)).
    Qed.
  End Engine.
End GuardFabric.
