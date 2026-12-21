(* SPDX-License-Identifier: Apache-2.0 *)
(* Indexed, finite store for the tree firmware. The PArray primitive
   is needed for the encoded ROM. Runtime allocations use IndexRam. *)
From WAFER Require Import TreeRunner.
From Coq Require Import NArith ZArith.
From Coq.Array Require PArray.
From Coq.extraction Require Import ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt
  ExtrOCamlInt63.
Extraction Language OCaml.
Set Warnings "-extraction-reserved-identifier".
Extraction Blacklist List String Array Int Int64 Char Bool Float Z.
Extract Constant N.to_nat => "(fun n -> n)".
Extract Constant N.of_nat => "(fun n -> n)".
Extract Constant Nat.eqb => "Big_int_Z.eq_big_int".
Extract Constant Nat.leb => "Big_int_Z.le_big_int".
Extract Constant Nat.ltb => "Big_int_Z.lt_big_int".
Extract Constant Coq.Array.PArray.array "'a" => "Parray.t".
Extraction Inline Coq.Array.PArray.array.
Extract Constant Coq.Array.PArray.make => "Parray.make".
Extract Constant Coq.Array.PArray.get => "Parray.get".
Extract Constant Coq.Array.PArray.set => "Parray.set".
Extract Constant Coq.Array.PArray.length => "Parray.length".
(* Coq 8.18 emits ill-formed OCaml for primitive array literals.
   Supply just the bytes. The extracted TreeSeed.decode still executes. *)
Extract Constant TreeImage.firmware => "Frozen.rom".
Extraction "runtime.ml" TreeRunner.initial TreeRunner.access TreeRunner.prepare
  TreeRunner.publish TreeRunner.invoke TreeRunner.returned TreeRunner.failure
  TreeRunner.fetch TreeRunner.current TreeRunner.history TreeRunner.measure.
