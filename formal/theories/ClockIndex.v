(* SPDX-License-Identifier: Apache-2.0 *)
(* Recover the routed clock tree from the accepted powered cells, without
   using a list of internal clock wire names from the backend. *)
From Sable Require Export RouteSeal.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations CellLogic.
Module ClockIndex.
  Import RouteSeal PlanRows Format.
  Local Open Scope uint63_scope.
  Definition marks:=PArray.array bool.
  Definition seed:=PArray.set (PArray.make 120000 false) 2 true.
  Definition buffer r:=negb (tag r=?0) &&
    match behavior (item r) with Buffer=>true|_=>false end.
  Definition feed (a:marks) r:=
    if buffer r && PArray.get a (source r) then PArray.set a (target r) true else a.
  Definition tree:=fold_left feed plan seed.
  Definition supplies (a:marks) r:=match behavior (item r) with
    | Rising=>PArray.get a (source r) && negb (PArray.get a (nth 1 (args (item r)) 0))
    | _=>true end.
  Definition connected (a:marks) r:=
    if buffer r then Bool.eqb (PArray.get a (source r)) (PArray.get a (target r))
    else negb (PArray.get a (target r)) &&
      match behavior (item r) with
      | Rising|Passive=>true
      | _=>forallb (fun i=>negb (PArray.get a i)) (args (item r))
      end.
  Definition proper (a:marks) r:=supplies a r && connected a r.
  Definition check:=let a:=tree in
    PArray.get a 2 && forallb (fun i=>Bool.eqb (PArray.get a i) (i=?2)) (Sites.range 0 first)
     && forallb (proper a) plan.
  Theorem verified:check=true.
  Proof. vm_compute. reflexivity. Qed.
End ClockIndex.
