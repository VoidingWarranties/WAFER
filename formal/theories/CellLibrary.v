(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export LeafSummary DeviceInstance.
From WAFER Require Import GdsCells LeafData.
From Coq Require Import List Bool.
Import ListNotations DeviceInstance LeafSummary.

Module CellLibrary.
  Definition file := GdsCells.stream.
  Definition masters :=
    match GdsStream.scan false file with Some (cs,None) => cs | _ => [] end.
  Definition entries := views file masters defs selected LeafData.hints.
  Definition table := match entries with Some ts => ts | None => [] end.
  Definition index := Format.array_of alias (alias::table).
  Example scanned :
    GdsStream.scan false file = Some (masters,None) /\ GdsStream.unique masters = true.
  Proof. split; vm_compute; reflexivity. Qed.
  Example checked : library file masters defs selected LeafData.hints = true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque masters file defs selected LeafData.hints.
  Theorem technology :
    GdsStream.scan false file = Some (masters,None) /\
    GdsStream.unique masters = true /\
    Exact.spells DeviceInstance.file 0%uint63
      (List.concat (Spice.encoded (Spice.lines DeviceInstance.file))) (Format.size DeviceInstance.file) /\
    Spice.distinct (map Spice.title defs) = true /\
    entries = Some table /\ Forall2 (represents file masters defs) selected table.
  Proof.
    split; [exact (proj1 scanned)|]. split; [exact (proj2 scanned)|].
    split; [exact (proj1 deck_and_devices)|]. split; [exact (proj1 (proj2 deck_and_devices))|].
    destruct (library_sound _ _ _ _ _ checked) as [ts [E T]].
    unfold table,entries. rewrite E. split; [reflexivity|exact T].
  Qed.
End CellLibrary.
