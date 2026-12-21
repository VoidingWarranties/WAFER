(* SPDX-License-Identifier: Apache-2.0 *)
(* One description, one technology, one submitted stream. The connectivity
   result and the synchronous digital simulation are separate claims. *)
From WAFER Require Export LayoutInstance Routed.
From Coq Require Import List.
Module Silicon.
  Import PowerModel SkyCells.
  Local Opaque circuit description Sequential.tick Sequential.stream Processor.gate_step
    LayoutInstance.macro DeviceInstance.defs DeviceInstance.file LayoutInstance.connectivity.
  Theorem macro :
    Exact.spells description 0%uint63
      (List.concat (Exact.listing lib description)) (Format.size description) /\
    Structure.check lib description = true /\
    Exact.spells DeviceInstance.file 0%uint63
      (List.concat (Spice.encoded (Spice.lines DeviceInstance.file))) (Format.size DeviceInstance.file) /\
    LayoutInstance.connectivity /\
    forall (q:Valuation.t) (p:Processor.inputs) ps, Bits.single (p RstN) = false ->
      Sequential.stream circuit (Sequential.tick circuit q p) ps =
        map Cut.sample (Processor.trace Processor.gate_step (lower_r Sequential.cleared) ps).
  Proof.
    destruct Routed.powered_macro as [B [S T]].
    split; [exact B|]. split; [exact S|].
    split; [exact (proj1 DeviceInstance.deck_and_devices)|].
    split; [exact LayoutInstance.hierarchical_lvs|exact T].
  Qed.
End Silicon.
