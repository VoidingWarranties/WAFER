(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Import BootCases.
From Coq Require Import NArith List.
Import ListNotations BootCases BootReplay.
Module BootMalformed.
  Local Open Scope N_scope.
  Theorem empty:delivered [] 0 [] 9371 2.
  Proof.
    apply (run [] 9371 2 eq_refl). vm_compute. reflexivity.
  Qed.
  Theorem truncated:delivered unfinished 0 [] 119952 2.
  Proof.
    apply (run unfinished 119952 2 eq_refl). vm_compute. reflexivity.
  Qed.
  Theorem excluded:delivered extension 0 [] 127305 2.
  Proof.
    apply (run extension 127305 2 eq_refl). vm_compute. reflexivity.
  Qed.
End BootMalformed.
