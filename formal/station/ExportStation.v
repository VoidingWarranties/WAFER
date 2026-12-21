(* SPDX-License-Identifier: Apache-2.0 *)
(* Standalone service behind the real FPGA guard and ASIC pins. *)
From WAFER Require Import Runner.
From Coq Require Import NArith ZArith.
From Coq.extraction Require Import ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt.
Extraction Language OCaml.
Set Warnings "-extraction-reserved-identifier".
Extraction Blacklist List String Array Int Int64 Char Bool Float Z.
Extract Constant N.to_nat => "(fun n -> n)".
Extract Constant N.of_nat => "(fun n -> n)".
Extract Constant Nat.eqb => "Big_int_Z.eq_big_int".
Extract Constant Nat.leb => "Big_int_Z.le_big_int".
Extract Constant Nat.ltb => "Big_int_Z.lt_big_int".
Extraction "runtime.ml" Runner.initial Runner.access Runner.prepare
  Runner.publish Runner.invoke Runner.returned Runner.failure Runner.fetch
  Runner.current Runner.history.
