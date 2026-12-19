(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootSegments.
  Local Open Scope N_scope.
  Theorem past_end:delivered segment 0 [] 259492 5.
  Proof.
    apply (run segment 259492 5 eq_refl). vm_compute. reflexivity.
  Qed.
End BootSegments.
