(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Import GuardLogic.
From Coq Require Import List.
From Coq.extraction Require Import ExtrOcamlZBigInt.
Definition graph {T} (a:Blast.Algebra T) (v:nat->T):=
  flat_map (BitNet.flatten a v) GuardLogic.all.
Extraction Language OCaml.
Extraction "guardReference.ml" graph GuardLogic.inputs GuardLogic.state GuardLogic.outputs.
