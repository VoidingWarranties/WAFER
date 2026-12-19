(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Receipt.
From Coq Require Import List NArith.
Import ListNotations.
Module Request.
  Local Open Scope N_scope.
  Definition input := (list N * N * list N)%type.
  Definition output := list N.
  Definition prepare (arg:input) : output :=
    let '(xs,n,ys):=arg in
    match CatalogBytes.decode n ys with
    | None=>[6]
    | Some e=>match Compact.predict e Receipt.cap xs with
      | Compact.Rejected r=>[Receipt.code r]
      | Compact.Prepared b _ _ us=>
        let rows:=Journal.rows b us in
        if Declarations.len rows<=?Receipt.events then
          0::Journal.start b::Journal.stream rows
        else [5] end end.
End Request.
