(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export PowerModel Structure.
Module StructureInstance.
  Import SkyCells PowerModel.
  Example checks : Structure.check lib description = true.
  Proof. vm_compute. reflexivity. Qed.
End StructureInstance.
