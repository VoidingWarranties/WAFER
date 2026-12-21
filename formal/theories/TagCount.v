(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Tagged.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module TagCount.
  Import Tagged.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GuardBus.reply GateDialogue.history BootRam.layout BootRam.start EchoGuest.reset
    EchoGuest.device PowerModel.circuit Sequential.tick.
  Local Notation normal:=StationWire.normal.
  Fixpoint count k q s (ds:list GuardStore.pulse) (hs:list (Processor.inputs*Peripheral.lanes)) {struct ds}:nat:=
    match ds,hs with
    | e::ds,(_,w)::hs=>
      if GuardPort.halted (snd (fst w)) then 1%nat else
      match step s k (GuardStore.probe q e w) (GuardStore.noise e) with
      | None=>O
      | Some (v,r)=>
        let y:=GuardRun.latch q (GuardStore.send e w r) in
        let n:=count k y v ds hs in if GuardEvents.wait q e w then n else S n end
    | _,_=>O end.
  Definition clocks k q s ds ps:=N.of_nat (count k (board q) s ds
    (GateDialogue.history PowerModel.circuit (chip q) ps)).
  Local Opaque step GuardStore.access GuardEvents.wait GuardEvents.events GuardPort.halted.
  Theorem elapsed {A B} (P:A->B->Prop) io model (wrap:A->Runner.state) k:
    implements io wrap k -> RamPort.refines P io model ->
    forall m s q ds hs z,P m s -> Forall normal ds -> GuardEvents.trace model q s ds hs=Some z ->
    count k q (wrap m) ds hs=Closed.clocks z.
  Proof.
    intros H D m s q ds. revert m s q. induction ds as [|e ds IH];
      intros m s q [|[p w] hs] z C N E;cbn [GuardEvents.trace] in E;try discriminate.
    cbn [count]. inversion N as [|? ? L K];subst.
    destruct (GuardPort.halted _);[injection E as <-;reflexivity|].
    rewrite (service _ _ _ H m (GuardStore.probe q e w) e L).
    destruct (RamLink.edge _ _ _ D q m s e w C) as [_ [J B0]].
    rewrite <-J in E.
    destruct (GuardEvents.wait _ _ _);[exact (IH _ _ _ _ _ B0 K E)|].
    destruct (GuardEvents.trace _ _ _ _ _) as [y|] eqn:T;[|discriminate].
    injection E as <-. exact (f_equal S (IH _ _ _ _ _ B0 K T)).
  Qed.
End TagCount.
