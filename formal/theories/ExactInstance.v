(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export PowerModel Exact.
From Coq Require Import List.
Module ExactInstance.
  Import PowerModel SkyCells.
  Example checked : Exact.layout lib description = true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem bytes : Exact.spells description 0%uint63
      (List.concat (Exact.listing lib description)) (Format.size description).
  Proof. exact (Exact.byte_exact _ _ checked). Qed.
End ExactInstance.
