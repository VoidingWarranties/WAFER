(* SPDX-License-Identifier: Apache-2.0 *)
(* No replacement hint table can hide these opens and shorts. The
   separate physical regressions mutate the full GDS, including pins. *)
From Sable Require Import Layout.
From Coq Require Import List Bool.
Import ListNotations Contact Connectivity.
Module LayoutFaults.
  Local Open Scope uint63_scope.
  Definition lower := Metal (Box 10 10 300 300) 3 3 0 1.
  Definition upper := Metal (Box 10 10 300 300) 4 4 0 1.
  Definition via := Metal (Box 60 60 260 260) 3 4 0 0.
  Definition other := Metal (Box 500 10 800 300) 3 3 0 2.
  Definition bridge := Metal (Box 200 80 610 240) 3 3 0 0.
  Definition original := [lower;upper;via;other].
  Definition open_net := [lower;upper;other].
  Definition shorted := bridge::original.
  Definition good := Format.array_of 0
    [4194304;70368748371970;35184376283136;8388611].
  Example intact : check 2 0 400 3 good original = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma layer p q :
    path open_net (fun a b => possible a b = true) p q -> low p = low q.
  Proof.
    intro H. induction H.
    - destruct H as [<-|[<-|[<-|[]]]], H0 as [<-|[<-|[<-|[]]]];
        try reflexivity; discriminate.
    - auto.
    - congruence.
  Qed.
  Theorem without_via n a s m hints : check n a s m hints open_net = false.
  Proof.
    destruct (check _ _ _ _ _ _) eqn:C; [|reflexivity].
    destruct (sound _ _ _ _ _ _ C _ possible_interpretation) as [_ E].
    specialize (E lower upper (or_introl eq_refl) (or_intror (or_introl eq_refl))
                   ltac:(intro H;apply (f_equal (Uint63.eqb 0)) in H;discriminate) ltac:(intro H;apply (f_equal (Uint63.eqb 0)) in H;discriminate)).
    pose proof (f_equal (Uint63.eqb 3) (layer _ _ (proj2 E eq_refl))). discriminate.
  Qed.
  Theorem added_bridge n a s m hints : check n a s m hints shorted = false.
  Proof.
    destruct (check _ _ _ _ _ _) eqn:C; [|reflexivity].
    destruct (sound _ _ _ _ _ _ C _ possible_interpretation) as [_ E].
    assert (A:In lower shorted) by (now right;left).
    assert (B:In bridge shorted) by now left.
    assert (D:In other shorted) by (now right;right;right;right;left).
    specialize (E lower other A D ltac:(intro H;apply (f_equal (Uint63.eqb 0)) in H;discriminate) ltac:(intro H;apply (f_equal (Uint63.eqb 0)) in H;discriminate)).
    assert (terminal lower = terminal other).
    { apply E. apply (join _ _ _ bridge).
      - apply edge; [exact A|exact B|reflexivity].
      - apply edge; [exact B|exact D|reflexivity]. }
    apply (f_equal (Uint63.eqb 1)) in H. discriminate.
  Qed.
End LayoutFaults.
