(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootLinkage.
  Local Open Scope N_scope.
  Theorem missing:delivered external 0 [] 231192 4.
  Proof.
    apply (run external 231192 4 eq_refl). vm_compute. reflexivity.
  Qed.
  Theorem provided:delivered external 1 catalog 269018 1.
  Proof.
    apply (proj1 (result external 1 catalog 269018 1 (proj1 (small external) eq_refl)
      (proj1 (small catalog) eq_refl))). vm_compute. reflexivity.
  Qed.
End BootLinkage.
