(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export PowerModel GateInstance.
Module PowerInstance.
  Import PowerModel GateInstance.
  Theorem projected : Powered.check graph targets circuit = true.
  Proof. vm_compute; reflexivity. Qed.
  Local Opaque circuit graph targets Cut.edge.
  Theorem edge base : Valuation.wf base -> Powered.evaluate base circuit = Cut.edge base.
  Proof.
    intro W. destruct (existence base W) as [rho [R [S [A E]]]].
    rewrite <- E. symmetry. exact (Powered.faithful _ _ _ projected _ _ R S A).
  Qed.
End PowerInstance.
