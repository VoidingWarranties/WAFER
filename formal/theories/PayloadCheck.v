(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export OpaquePayload.
From Coq Require Import List NArith.
Import ListNotations BootVariation OpaquePayload.
Module PayloadCheck.
  Local Open Scope N_scope.
  Lemma skip:audit extra blanks [] 98659=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem ignored bs:length bs=16%nat ->
    BootReplay.delivered (extra++raw bs) 0 [] 98659 1.
  Proof.
    intro L. exact (accepted extra bs _ _ L eq_refl ltac:(discriminate) (custom_answer _ L) (custom_match _ L) skip).
  Qed.
  Lemma segment:audit header blanks [] 266227=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem copied bs:length bs=16%nat ->
    BootReplay.delivered (header++raw bs) 0 [] 266227 1.
  Proof.
    intro L. exact (accepted header bs _ _ L eq_refl ltac:(discriminate) (active_answer _ L) (active_match _ L) segment).
  Qed.
End PayloadCheck.
