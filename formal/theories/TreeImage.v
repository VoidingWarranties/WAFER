(* SPDX-License-Identifier: Apache-2.0 *)
(* The proof checks the frozen ROM directly. OCaml extraction and
   hash-consing are convenient ways to find an image, never hypotheses. *)
From WAFER Require Export TreeROM TreeBoot TreeControl.
From Coq Require Import Uint63 List NArith.
Import ListNotations.
Declare ML Module "wafer_data.words".
Module TreeImage.
  Import Sapling TreeStore TreeControl.
  Local Open Scope N_scope.
  WAFERWords firmware "boot/prepare.rom".
  Theorem packed:TreeROM.decode firmware=Some TreeBoot.program.
  Proof. apply TreeROM.exact. vm_compute. reflexivity. Qed.
  Definition seed rom xs n ys :=
    match TreeROM.decode rom with
    | Some program=>Some (Store [program;TreeBoot.input xs n ys] [])
    | None=>None end.
  Definition final ws:=Store [TreeBoot.bytes ws] [].
  Definition initial xs n ys := Store [TreeBoot.program;TreeBoot.input xs n ys] [].
  Theorem boot xs n ys:
    seed firmware xs n ys=Some (initial xs n ys) /\
    span 0 (initial xs n ys) 0 (final (Request.prepare (xs,n,ys))).
  Proof.
    split;[unfold seed;now rewrite packed|]. apply complete,TreeBoot.runs_all.
  Qed.
End TreeImage.
