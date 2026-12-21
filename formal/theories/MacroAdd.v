(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export FullAdd GateDialogue Routed.
From Coq Require Import NArith List.
Module MacroAdd.
  Import PowerModel FullAdd.
  Local Opaque io circuit description.
  Theorem round_trip :
    Exact.spells description 0%uint63
       (List.concat (Exact.listing SkyCells.lib description)) (Format.size description) /\
    Structure.check SkyCells.lib description = true /\
    GateDialogue.exact io fuel init Peripheral.Idle result circuit /\
    Closed.status result = 0%N /\
    Closed.log result = events /\
    Snapshot.get (Closed.state result) 2 0 = Some 42%N /\
    SampleImage.correct (Snapshot.data (Closed.state result) 2 0).
  Proof.
    split; [exact ExactInstance.bytes|]. split; [exact StructureInstance.checks|].
    split; [exact (GateDialogue.executable _ _ _ _ _ _ Routed.ground PowerInstance.edge FullAdd.execute)|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|exact FullAdd.agrees].
  Qed.
End MacroAdd.
