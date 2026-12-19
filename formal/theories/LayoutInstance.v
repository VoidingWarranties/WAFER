(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Layout CellLibrary PowerModel.
From Sable Require Import GdsChip ForestData.

Module LayoutInstance.
  Definition macro := GdsChip.stream.
  Definition connectivity := Layout.matches macro CellLibrary.file SkyCells.lib
     PowerModel.description CellLibrary.table CellLibrary.masters DeviceInstance.defs
     DeviceInstance.selected.
  Example checked : Layout.check macro CellLibrary.file SkyCells.lib
     PowerModel.description CellLibrary.table ForestData.hints = true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque macro CellLibrary.file CellLibrary.table CellLibrary.masters
    PowerModel.description DeviceInstance.defs DeviceInstance.selected SkyCells.lib.
  Theorem hierarchical_lvs : connectivity.
  Proof.
    unfold connectivity. apply (Layout.lvs _ _ _ _ _ _ _ _ ForestData.hints).
    - exact (proj1 CellLibrary.technology).
    - exact (proj2 (proj2 (proj2 (proj2 (proj2 CellLibrary.technology))))).
    - exact checked.
  Qed.
End LayoutInstance.
