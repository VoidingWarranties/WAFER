(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export DeviceContracts SkyCells.
From Sable Require Import DeviceData.
From Coq Require Import List String Bool.
Import ListNotations Format SkyCells Spice DeviceContracts.
Module DeviceInstance.
  Definition file := deck DeviceData.spice DeviceData.extent.
  Definition defs := sections file.
  Definition selected := tl masters.
  Example intact : exact_file file = true.
  Proof. vm_compute. reflexivity. Qed.
  Example unambiguous : distinct (map title defs) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example checked : forallb (check defs) selected = true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque defs file selected.
  Theorem deck_and_devices :
    Exact.spells file 0%uint63 (List.concat (encoded (lines file))) (size file) /\
    distinct (map title defs) = true /\
    forall m, In m selected -> validated defs m.
  Proof.
    split; [exact (faithful file intact)|].
    split; [exact unambiguous|].
    intros m I. apply validates. exact (proj1 (forallb_forall _ _) checked _ I).
  Qed.
  Definition nand2 :=
    make_master "sky130_fd_sc_hd__nand2_2" ["A";"B"] "Y" true
      (CellLogic.Combinational [[(0%nat,true)];[(1%nat,true)]]).
  Local Transparent selected.
  Lemma contains_nand : In nand2 selected.
  Proof.
    change (In nand2 (tl masters)).
    apply (nth_error_In _ 78). vm_compute. reflexivity.
  Qed.
  Local Opaque selected.
  Theorem nand2_behavior :
    exists c, resolve defs nand2 = Some c /\
      forall a b x y k,
        Settled.agrees x (StaticCell.supply_inputs [a;b]) ->
        Switch.ticks (network c) (StaticCell.internal 2) (StaticCell.delay+k) x y ->
        Switch.isolated (Switch.devices (network c)) y /\
        y (port c) = negb (a && b) /\
        Switch.drives (Switch.devices (network c)) y (negb (a && b)) (port c).
  Proof.
    destruct (proj2 (proj2 deck_and_devices) nand2 contains_nand) as [c [R M]].
    exists c. split; [exact R|]. intros a b x y k X T.
    destruct (M [a;b] x y k eq_refl X T) as [S P].
    split; [exact S|]. apply P. destruct a,b; now left.
  Qed.
End DeviceInstance.
