(* SPDX-License-Identifier: Apache-2.0 *)
(* Smaller primitive array literals bound the cost of independent replay
   with Coq 8.18. The resulting data are ordinary immutable arrays. *)
From WAFER Require Export Format.
From Coq Require Import List.
Import Format.
Module BlockData.
  Local Open Scope uint63_scope.
  Definition join (blocks:list words) : words :=
    let n := fold_left (fun len block => len + PArray.length block) blocks 0 in
    let indexed := array_of (PArray.make 0 0) blocks in
    tabulate n 0 (fun i => PArray.get (PArray.get indexed (i >> 14)) (i land 16383)).
End BlockData.
