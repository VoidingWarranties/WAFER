(* SPDX-License-Identifier: Apache-2.0 *)
(* Join the two Verilog renderings, extracted devices and GDS, and
   the shared release contract on a single IHP floorplan. *)
From WAFER Require Export WAFERRelease IhpRouting IhpLibrary Silicon.
From Coq Require Import List.
Module IhpRelease.
  Import PowerModel IhpCells.
  Local Opaque description circuit lib ExactInstance.gl DeviceInstance.file
    LayoutInstance.connectivity PlanRows.plan Sequential.tick Sequential.stream
    Processor.gate_step TreeGuardEnd.physical EndToEnd.firmware.
  Theorem wafer :
    Exact.spells ExactInstance.gl 0%uint63
      (List.concat (Exact.render false lib description)) (Format.size ExactInstance.gl) /\
    Exact.spells description 0%uint63
      (List.concat (Exact.listing lib description)) (Format.size description) /\
    Structure.check lib description = true /\
    Exact.spells DeviceInstance.file 0%uint63
      (List.concat (Spice.encoded (Spice.lines DeviceInstance.file))) (Format.size DeviceInstance.file) /\
    IhpLibrary.matches /\ LayoutInstance.connectivity /\
    (forall (q:Valuation.t) (p:Processor.inputs) ps, Bits.single (p RstN) = false ->
      Sequential.stream circuit (Sequential.tick circuit q p) ps =
        map Cut.sample (Processor.trace Processor.gate_step (lower_r Sequential.cleared) ps)) /\
    TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b, MetalProof.package b /\ IhpRouting.bank b /\
      (forall r, In r PlanRows.plan -> CellLogic.behavior (Format.item r) = CellLogic.Rising ->
        IhpRouting.wired b r) /\
      WAFERRelease.contract b (fun p q => Contact.possible p q = true) /\
      forall R, Connectivity.interpretation R -> WAFERRelease.contract b R.
  Proof.
    split; [exact ExactInstance.submitted_bytes|].
    destruct Silicon.macro as [P [S [D [L T]]]].
    split; [exact P|]. split; [exact S|]. split; [exact D|].
    split; [exact IhpLibrary.masters|]. split; [exact L|]. split; [exact T|].
    destruct WAFERRelease.wafer as [G [F [b [M C]]]].
    split; [exact G|]. split; [exact F|]. exists b. split; [exact M|].
    split; [exact (IhpRouting.registers b (proj1 M))|].
    split; [exact (IhpRouting.reset_connection b (proj1 M))|exact C].
  Qed.
End IhpRelease.
