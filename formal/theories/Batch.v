(* SPDX-License-Identifier: Apache-2.0 *)
(* Compute control decisions once per clock instead of once per
   register. Accumulate assignments to a destination register file.
   Every signal continues to read the source file. *)
From Sable Require Export Mirror.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Words Mirror.
Module Batch.
  Local Open Scope N_scope.
  Record patch:=Edit {
    slow:Mirror.patch;
    apply_to:file->pins->file->file;
    same:forall s p d r,apply_to s p d r=run slow s p r (d r)
  }.
  Definition skip:=Edit Mirror.skip (fun _ _ d=>d) (fun _ _ _ _=>eq_refl).
  Definition reset:=Edit Mirror.reset (fun _ _ _ _=>0) (fun _ _ _ _=>eq_refl).
  Definition change r x (d:file):file:=fun i=>if reg_eq_dec r i then x else d i.
  Definition put r (v:signal (width r)) :=
    Edit (Mirror.put r v) (fun s p d=>change r (compute v s p) d)
      (fun _ _ _ _=>eq_refl).
  Definition both (a b:patch):patch.
  Proof.
    refine (Edit (Mirror.both (slow a) (slow b))
      (fun s p d=>apply_to b s p (apply_to a s p d)) _).
    intros s p d r. rewrite !same. reflexivity.
  Defined.
  Definition either (c:bit) (a b:patch):patch.
  Proof.
    refine (Edit (Mirror.either c (slow a) (slow b))
      (fun s p d=>if truth (compute c s p) then apply_to a s p d else apply_to b s p d) _).
    intros s p d r. cbn [Mirror.either run].
    destruct (truth (compute c s p));apply same.
  Defined.
End Batch.
