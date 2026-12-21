(* SPDX-License-Identifier: Apache-2.0 *)
(* Bind the indices used by switches (ground, supply, arguments, driver)
   to the physical terminal codes. Clock routing is checked separately. *)
From WAFER Require Export RouteSeal.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations CellLogic.
Module PortRules.
  Local Open Scope uint63_scope.
  Import RouteSeal PlanRows Format LeafSummary.
  Definition code j:=1+Cut.code j.
  Definition node v:=1+driver v.
  Definition arity v:=length (inputs (usage v)).
  Definition position n j:=
    let i:=code (2+j)%nat in
    (2 <? i) && (i<=?2+Cut.code n) && Nat.eqb (Z.to_nat (to_Z (i-3))) j.
  Definition output_ok v:=
    match function (usage v) with
    | Passive=>driver v=?0
    | _=>negb (driver v=?0) && (2 <? node v) && (2+Cut.code (arity v) <? node v)
    end.
  Definition numbered v:=output_ok v && forallb (position (arity v)) (seq 0 (arity v)).
  Definition within d:=(dest d <? 120000) &&
    forallb (fun w=>w <? 120000) (args d).
  Definition unchanged ps i:=normal ps i=?i.
  Definition check:=
    forallb numbered CellLibrary.table &&
    forallb (fun r=>within (item r)) plan &&
    forallb (unchanged (RouteIndex.mapped entries)) (Sites.range 0 21).
  Theorem verified:check=true.
  Proof. vm_compute. reflexivity. Qed.
End PortRules.
