(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Cut.
From WAFER Require Import GraphData.
From Coq Require Import List.
Module Reference.
  Definition graph := Cut.as_list Cut.decode GraphData.nodes.
  Definition endpoints := Cut.as_list (fun x => x) GraphData.results.
  Example bits : List.length endpoints = 647%nat.
  Proof. vm_compute; reflexivity. Qed.
  Example acyclic : Aig.ordered Cut.last graph = true.
  Proof. vm_compute; reflexivity. Qed.
  Example checked : Cut.check graph endpoints = true.
  Proof. vm_compute; reflexivity. Qed.
  Theorem internal_circuit rho base :
    Valuation.wf rho -> Aig.sat rho graph -> Aig.agrees Cut.last rho base ->
    map (Aig.value rho) endpoints = Cut.edge base.
  Proof. exact (Cut.exact_edge _ _ checked rho base). Qed.
  Theorem covers_all_inputs base : Valuation.wf base ->
    exists rho, Valuation.wf rho /\ Aig.sat rho graph /\ Aig.agrees Cut.last rho base /\
                map (Aig.value rho) endpoints = Cut.edge base.
  Proof.
    intro W. destruct (Aig.realizable _ _ acyclic base) as [rho [S A]].
    pose proof (Aig.wf_agree Cut.last _ _ eq_refl W A) as R.
    exists rho. split; [exact R|]. split; [exact S|]. split; [exact A|].
    now apply internal_circuit.
  Qed.
End Reference.
