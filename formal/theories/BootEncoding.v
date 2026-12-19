(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootEncoding.
  Local Open Scope N_scope.
  Theorem nonminimal:delivered padded 0 [] 108787 1.
  Proof.
    apply (run padded 108787 1 eq_refl). vm_compute. reflexivity.
  Qed.
  Theorem header:delivered Binary.preamble 0 [] 62297 1.
  Proof.
    apply (run Binary.preamble 62297 1 eq_refl). vm_compute. reflexivity.
  Qed.
End BootEncoding.
