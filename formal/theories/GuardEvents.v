(* SPDX-License-Identifier: Apache-2.0 *)
(* Reconstruct a complete active-clock and transaction log from actual
   RAM operations and accepted beats. A syntactically bad request or
   firewall denial is visible on the handshake with no store operation. *)
From WAFER Require Export GuardFabric.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardEvents.
  Local Open Scope N_scope.
  Local Opaque GuardStore.back GuardStore.serve GuardStore.probe.
  Local Opaque GuardRun.latch GuardRun.restore GuardRun.output.
  Definition handshake (p:Processor.inputs):=Mirror.sampled p UIO.
  Lemma observed x c:c<256 -> handshake (Cycle.pads x c)=c.
  Proof. apply Cycle.control_pin. Qed.
  Lemma refusal k s x f r:
    negb (GuardPort.request true k s x f) && (GuardPort.control true k s x f r=?3)=
      true && GuardPort.valid f && GuardPort.bad k s x f.
  Proof.
    unfold GuardPort.control,GuardPort.error,GuardPort.ack,GuardPort.request.
    destruct (GuardPort.valid f),(GuardPort.bad k s x f),(GuardPort.transfer s);reflexivity.
  Qed.
  Lemma width k s x f r:GuardPort.control true k s x f r<256.
  Proof. unfold GuardPort.control. destruct (GuardPort.error true k s x f r),(GuardPort.ack true k s x f r);reflexivity. Qed.
  Section Survey.
    Context {X:Type} (io:Peripheral.port X).
    Definition suppressed a p:=negb (GuardBus.valid a) && (handshake p=?3).
    Definition events q m e w (p:Processor.inputs):=
      let a:=GuardStore.probe q e w in
      if suppressed a p then [Peripheral.Failed (GuardStore.descriptor a)] else GuardPort.log (GuardStore.serve io q m e w).
    Definition wait q e w:=GuardBus.valid (GuardStore.probe q e w) && negb (GuardPort.ready (GuardStore.noise e)).
    Fixpoint trace q m (es:list GuardStore.pulse) (hs:list (Processor.inputs*Peripheral.lanes)) :=
      match es,hs with
      | e::es,(p,w)::hs =>
        let v:=GuardStore.update io q m e w in let a:=GuardStore.store io q m e w in
        if GuardPort.halted (snd (fst w)) then Some (Closed.finish a (fst (fst w)))
        else if wait q e w then trace v a es hs
             else option_map (Closed.prefix (events q m e w p)) (trace v a es hs)
      | _,_=>None end.
    Definition final (out:GuardTrace.outcome X):=
      match out with GuardTrace.Complete z=>Some z|_=>None end.
    Variable t:Handoff.phase.
    Hypothesis active:GuardPhase.executing t=true.
    Lemma accepted q m e x f y s:GuardPhase.linked q t s -> GuardStore.bounded e -> GuardStore.legal (x,f,y) ->
      let n:=GuardStore.noise e in let k:=Handoff.private t in
      let p:=GuardPort.returned io true k s x f m n in
      events q m e (x,f,y) p=GuardPort.log_of io true k s x f m n /\
      wait q e (x,f,y)=GuardTrace.paused k s x f n.
    Proof.
      intros D N V n k p. unfold events,wait. rewrite (GuardStore.probing t s q e _ active D V N).
      rewrite (proj1 (GuardStore.transfer io q m e x f y t s active D V N)).
      split;[|reflexivity]. unfold suppressed,p,GuardPort.returned,GuardPort.log_of.
      rewrite observed by apply width.
      cbn [GuardStore.offered GuardBus.valid]. rewrite refusal. reflexivity.
    Qed.
    Lemma prefix events out:option_map (Closed.prefix events) (final out)=final (GuardTrace.push events out).
    Proof. destruct out;reflexivity. Qed.
    Theorem replay s m ds hs out:
      GuardTrace.wired io (Handoff.private t) s m ds hs out -> out<>GuardTrace.Broken ->
      GuardStore.connections hs -> forall q es,GuardPhase.linked q t s -> Forall GuardStore.bounded es -> ds=map GuardStore.noise es ->
      trace q m es hs=final out.
    Proof.
      intro W. induction W as [s m|s m n ns x f y E|s m n ns x f y I F0|
        s m n ns x f y hs out I F0 K IH];intros G C q [|e es] D B J;try discriminate;try contradiction.
      - reflexivity.
      - cbn [map] in J. injection J as -> ->. inversion B as [|? ? N _];subst.
        inversion C as [|? ? V _];subst. change (GuardStore.legal (x,f,y)) in V.
        cbn [trace fst snd]. rewrite F0,(GuardLink.store io t active q m e x f y s D N V). reflexivity.
      - cbn [map] in J. injection J as -> ->. inversion B as [|? ? N Q];subst.
        inversion C as [|? ? V Y];subst. change (GuardStore.legal (x,f,y)) in V.
        pose proof (proj2 (proj2 (GuardStore.transfer io q m e x f y t s active D V N))) as U.
        cbv zeta in U. rewrite (GuardLink.quiet t s x f active I F0) in U.
        pose proof (IH (GuardLink.progress _ _ _ _ _ _ _ G) Y _ es U Q eq_refl) as R0.
        destruct (accepted q m e x f y s D N V) as [A W].
        cbn [trace fst snd]. rewrite F0,A,W,(GuardLink.store io t active q m e x f y s D N V),R0.
        unfold GuardTrace.before. destruct (GuardTrace.paused _ _ _ _ _);[reflexivity|apply prefix].
    Qed.
  End Survey.
End GuardEvents.
