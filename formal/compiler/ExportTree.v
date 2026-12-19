(* SPDX-License-Identifier: Apache-2.0 *)
(* This proposes a DAG, checked independently from its actual bytes. *)
From Sable Require Import TreeBoot.
From Coq.extraction Require Import ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt.
Extraction Language OCaml.
Set Warnings "-extraction-reserved-identifier".
Extraction Blacklist List String Array Int Int64 Char Bool Float Z.
Extraction "treeCode.ml" TreeBoot.program.
