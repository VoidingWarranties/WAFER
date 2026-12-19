(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent negative tests on the actual evidence. Every fault is a
   proposition about a rejected instance, checked by the kernel. *)
From Sable Require Import Routed GateData.
From Coq Require Import List.
Import ListNotations PowerModel GateInstance CellLogic.

Module Faults.
  Local Open Scope uint63_scope.
  Definition accepts ds :=
    Powered.check graph targets (Powered.Program (Powered.capacity circuit) ds).
  Definition cells := Powered.cells circuit.
  Definition change d ins key := Device (behavior d) ins (dest d) key.
  Definition swap d :=
    let i := slot d in
    change d (args d) (if i =? 4 then 6 else if i =? 6 then 4 else i).
  Definition wrong_d d :=
    if slot d =? 4 then change d [hd 0 (args d); 5] 4 else d.
  Definition enable d :=
    if dest d =? 23 then Device Buffer [5] 23 0 else d.
  Definition inverted_reset := Device (Combinational [[(0%nat,true)]]) [4] 4 0.

  Example mapping : accepts (map swap cells) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example gate_input : accepts (map wrong_d cells) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example output_enable : accepts (map enable cells) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example polarity : accepts (inverted_reset::cells) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example absent :
    Compare.verify extra targets GateData.mismatch (Resolution.Cert 1 [] 0) = false.
  Proof. vm_compute; reflexivity. Qed.

  Import Format SkyCells.
  Definition replace w bytes order :=
    Witness bytes (size w) (spans w) (declarations w) (instances w) order.
  Example header :
    Exact.layout lib (replace description (PArray.set (raw description) 0 0)
                             (schedule description)) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example duplicate :
    let s := schedule description in
    Structure.schedule_ok (replace description (raw description)
                             (PArray.set s 1 (PArray.get s 0))) = false.
  Proof. vm_compute; reflexivity. Qed.
End Faults.
