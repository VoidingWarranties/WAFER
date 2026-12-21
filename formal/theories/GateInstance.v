(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Compare.
From WAFER Require Import GateData.
From Coq Require Import List.
Import ListNotations.

Module GateInstance.
  Definition extra := Cut.as_list Cut.decode GateData.extension.
  Definition targets := Cut.as_list (fun x => x) GateData.observations.
  Definition conflict := GateData.conflict.
  Definition certificate :=
    Resolution.Cert (Uint63.add conflict 1) GateData.resolution conflict.
  Definition graph := Compare.all_nodes extra.
  Example verified : Compare.verify extra targets GateData.mismatch certificate = true.
  Proof. vm_compute. reflexivity. Qed.

  Local Opaque extra targets Cut.edge.
  Theorem agreement rho base :
    Valuation.wf rho -> Aig.sat rho graph -> Aig.agrees Cut.last rho base ->
      map (Aig.value rho) targets = Cut.edge base.
  Proof. exact (Compare.circuit _ _ _ _ verified rho base). Qed.
  Theorem existence base : Valuation.wf base ->
    exists rho, Valuation.wf rho /\ Aig.sat rho graph /\
      Aig.agrees Cut.last rho base /\ map (Aig.value rho) targets = Cut.edge base.
  Proof. exact (Compare.satisfiable _ _ _ _ verified base). Qed.
End GateInstance.
