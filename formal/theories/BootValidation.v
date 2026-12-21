(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootValidation.
  Local Open Scope N_scope.
  Theorem limits:delivered invalid 0 [] 112440 3.
  Proof.
    apply (run invalid 112440 3 eq_refl). vm_compute. reflexivity.
  Qed.
  Theorem locals:delivered over 0 [] 309094 6.
  Proof.
    apply (run over 309094 6 eq_refl). vm_compute. reflexivity.
  Qed.
End BootValidation.
