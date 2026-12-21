(* SPDX-License-Identifier: Apache-2.0 *)
(* The fast evaluator preserves successful and failed executions,
   transaction contents and exact cycle counts. *)
From WAFER Require Export BatchClock Closed.
From Coq Require Import Bool NArith List.
Import Peripheral.
Module BatchRun.
  Section Execution.
    Context {M:Type} (io:port M).
    Fixpoint run (fuel:nat) m l s:option (Closed.result M):=
      match fuel with
      | O=>None
      | S k=>
        let w:=BatchClock.observe s in
        if enabled w && negb (Closed.valid s) then None else
        match respond io m l w with
        | None=>None
        | Some (Stop n)=>Some (Closed.finish m n)
        | Some (Drive a c u t es)=>
          option_map (Closed.prefix es) (run k t u (BatchClock.tick s (Cycle.pads a c)))
        end
      end.
    Local Opaque respond PhysicalState.observe PhysicalState.tick.
    Theorem same fuel m l s : run fuel m l s=Closed.run io fuel m l s.
    Proof.
      revert m l s. induction fuel as [|k IH];intros m l s;[reflexivity|].
      cbn [run Closed.run]. rewrite BatchClock.pads.
      destruct (_ && _);[reflexivity|]. destruct (respond _ _ _ _) as [[|a c u t es]|];
        try reflexivity. now rewrite BatchClock.next,IH.
    Qed.
  End Execution.
End BatchRun.
