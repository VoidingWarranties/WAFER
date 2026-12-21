(* SPDX-License-Identifier: Apache-2.0 *)
(* Timings are proposals, not axioms. Check every evaluator step:
   each advertised length ends exactly at the first halt and no
   command exceeds the physical data, control or node capacity. *)
From WAFER Require Export RelayFees RelayCases.
From Coq Require Import List Bool.
Import ListNotations.
Module RelayFunds.
  Import RelayFees RelayCases.
  Theorem exports:paid exports_commands=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem elem:paid elem_commands=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem linking:paid linking_commands=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem imports:paid imports_commands=true.
  Proof. vm_compute. reflexivity. Qed.
End RelayFunds.
