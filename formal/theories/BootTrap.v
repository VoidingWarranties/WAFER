(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootTrap.
  Local Open Scope N_scope.
  Theorem trapping:delivered trap 0 [] 420321 1.
  Proof.
    apply (run trap 420321 1 eq_refl). vm_compute. reflexivity.
  Qed.
End BootTrap.
