(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export PowerInstance StructureInstance ExactInstance Sequential.
From Coq Require Import List.

Module Routed.
  Import PowerModel SkyCells.
  Example ground : Sequential.low_fixed circuit = true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque circuit description Sequential.tick Sequential.stream Processor.gate_step.
  Theorem register_map q s p :
    Boundary.related q s ->
    Boundary.related (Sequential.tick circuit q p) (Processor.rule_step s p) /\
    Sequential.pins circuit q p = Boundary.visible (Processor.rule_step s p).
  Proof. exact (Sequential.preserved _ q s p ground PowerInstance.edge). Qed.
  Theorem reset q (p:Processor.inputs) :
    Bits.single (p RstN) = false ->
    Boundary.related (Sequential.tick circuit q p) Sequential.cleared.
  Proof. exact (Sequential.reset _ q p ground PowerInstance.edge). Qed.
  Theorem powered_macro :
    Exact.spells description 0%uint63
       (List.concat (Exact.listing lib description)) (Format.size description) /\
    Structure.check lib description = true /\
    forall (q:Valuation.t) (p:Processor.inputs) ps, Bits.single (p RstN) = false ->
      Sequential.stream circuit (Sequential.tick circuit q p) ps =
        map Cut.sample (Processor.trace Processor.gate_step (lower_r Sequential.cleared) ps).
  Proof.
    split; [exact ExactInstance.bytes|].
    split; [exact StructureInstance.checks|].
    intros q p ps. exact (Sequential.after_reset _ q p ps ground PowerInstance.edge).
  Qed.
End Routed.
