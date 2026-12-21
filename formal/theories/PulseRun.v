(* SPDX-License-Identifier: Apache-2.0 *)
(* Run each individual clock with a persistent register array.
   Preserve failures as well as the command, bus log and time. *)
From WAFER Require Export QuickClock.
From Coq Require Import NArith Bool List Lia.
From Coq Require PArray.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module PulseRun.
  Local Open Scope N_scope.
  Lemma outputs_only:Quick.slow QuickLogic.Bus.pins=Logic.Bus.pins.
  Proof. reflexivity. Qed.
  Local Opaque QuickLogic.update QuickLogic.Bus.pins Mirror.run.
  Definition sense m:=PhysicalState.outputs
    (BankArray.get (Quick.apply_to QuickLogic.Bus.pins m no_inputs BankArray.blank)).
  Lemma pin m:sense m=observe (BankArray.view m).
  Proof.
    pose proof (proj2 (Quick.correct QuickLogic.Bus.pins m no_inputs _ BankArray.size)) as V.
    unfold sense,observe,PhysicalState.outputs,Cycle.view,Mirror.execute.
    rewrite !V,outputs_only.
    unfold BankArray.blank,BankArray.view,BankArray.get. now rewrite !Coq.Array.PArray.get_make,!read_clear.
  Qed.
  Definition advance m p:=Coq.Array.PArray.copy (Quick.apply_to QuickLogic.update m (sampled p) m).
  Theorem next m p:BankArray.shape m ->
    BankArray.shape (advance m p) /\ BankArray.view (advance m p)=tick (BankArray.view m) p.
  Proof.
    intro H. unfold advance.
    destruct (Quick.correct QuickLogic.update m (sampled p) m H) as [K V].
    split;[unfold BankArray.shape;now rewrite Coq.Array.PArray.length_copy|].
    rewrite QuickClock.compact. unfold PhysicalState.tick.
    apply PhysicalState.same. intros r E.
    rewrite V,QuickClock.schedule,Clock.select. unfold Clock.step,Logic.program. rewrite E.
    unfold Mirror.execute. assert (Y:BankArray.get m r=BankArray.view m r).
    { unfold BankArray.view. now rewrite read_clear,E. }
    now rewrite Y.
  Qed.
  Section Device.
    Context {M:Type} (io:port M).
    Local Opaque respond sense observe advance tick BankArray.view Closed.valid.
    Fixpoint simulate n (s:M) l m:option (Closed.result M):=
      match n with
      | O=>None
      | S k=>let w:=sense m in
        if enabled w && negb (Closed.valid (BankArray.view m)) then None else
        match respond io s l w with
        | Some (Stop c)=>Some (Closed.finish s c)
        | Some (Drive a c u r es)=>
          option_map (Closed.prefix es) (simulate k r u (advance m (Cycle.pads a c)))
        | None=>None end
      end.
    Lemma same n s l m:BankArray.shape m ->
      simulate n s l m=Closed.run io n s l (BankArray.view m).
    Proof.
      revert s l m. induction n as [|k IH];intros s l m H;[reflexivity|].
      cbn [simulate Closed.run]. rewrite pin.
      destruct (_ && _);[reflexivity|]. destruct (respond _ _ _ _) as [[|a c u t es]|];
        try reflexivity.
      destruct (next m (Cycle.pads a c) H) as [K V]. now rewrite (IH _ _ _ K),V.
    Qed.
    Definition run n s:=simulate n s Idle BankArray.blank.
    Theorem exact n s:run n s=Closed.run io n s Idle PhysicalState.empty.
    Proof. unfold run. now rewrite (same _ _ _ _ BankArray.size),BankArray.zero. Qed.
  End Device.
End PulseRun.
