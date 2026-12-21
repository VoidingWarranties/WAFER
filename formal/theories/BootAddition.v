(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootAddition.
  Local Open Scope N_scope.
  Theorem add:delivered SampleImage.bytes 0 [] 470822 1.
  Proof.
    apply (run SampleImage.bytes 470822 1 eq_refl). vm_compute. reflexivity.
  Qed.
End BootAddition.
