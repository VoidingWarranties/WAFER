(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootStart.
  Local Open Scope N_scope.
  Theorem committing:delivered normal 0 [] 399966 1.
  Proof.
    apply (run normal 399966 1 eq_refl). vm_compute. reflexivity.
  Qed.
End BootStart.
