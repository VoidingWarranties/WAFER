(* SPDX-License-Identifier: Apache-2.0 *)
(* Exact erasure of the accelerated update. Only inputs and the
   35 retained fields contribute to the state of the next clock. *)
From Sable Require Export QuickLogic Burst.
From Coq Require Import NArith Bool List Lia.
From Coq Require PArray.
Import ListNotations Processor Mirror PhysicalState.
Module QuickClock.
  Local Open Scope N_scope.
  Lemma schedule:Quick.slow QuickLogic.update=Logic.update.
  Proof.
    lazy beta iota zeta delta -[Mirror.put Mirror.both Mirror.either Mirror.skip Mirror.reset
      Mirror.lit Mirror.rd Mirror.pin Mirror.cmp Mirror.inv Mirror.band Mirror.bor Mirror.bxor
      Mirror.cat Mirror.eqs Mirror.nes Mirror.plus Mirror.minus Mirror.cut Mirror.mux number width].
    reflexivity.
  Qed.
  (* Bound the length of the persistent array's undo chain even while
     the VM keeps a reference to the initial register file. *)
  Lemma compact m:BankArray.view (Coq.Array.PArray.copy m)=BankArray.view m.
  Proof.
    apply PhysicalState.same. intros r E. unfold BankArray.get.
    apply Coq.Array.PArray.get_copy.
  Qed.
  Definition tick m:=Coq.Array.PArray.copy (Quick.apply_to QuickLogic.update m (sampled Closed.idle) m).
  Theorem execute m:BankArray.shape m ->
    BankArray.shape (tick m) /\ BankArray.view (tick m)=Machine.step (BankArray.view m).
  Proof.
    intro H. unfold tick.
    destruct (Quick.correct QuickLogic.update m (sampled Closed.idle) m H) as [K V].
    split;[unfold BankArray.shape;now rewrite Coq.Array.PArray.length_copy|].
    rewrite compact. unfold Machine.step,PhysicalState.tick.
    apply PhysicalState.same. intros r E.
    rewrite V,schedule,Clock.select. unfold Clock.step,Logic.program. rewrite E.
    unfold Mirror.execute. assert (Y:BankArray.get m r=BankArray.view m r).
    { unfold BankArray.view. now rewrite read_clear,E. }
    now rewrite Y.
  Qed.
End QuickClock.
