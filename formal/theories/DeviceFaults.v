(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export DeviceInstance.
From Coq Require Import List String Bool.
Import ListNotations Format SkyCells Spice DeviceContracts DeviceInstance.
Module DeviceFaults.
  Local Open Scope string_scope.
  Definition ff name :=
    make_master name ["CLK";"D"] "Q" true CellLogic.Rising.
  Definition ff2 := ff "sky130_fd_sc_hd__dfxtp_2".
  Definition ff4 := ff "sky130_fd_sc_hd__dfxtp_4".
  Example sequential : validated defs ff2 /\ validated defs ff4.
  Proof.
    split; apply (proj2 (proj2 deck_and_devices)).
    - apply (nth_error_In _ 65). vm_compute. reflexivity.
    - apply (nth_error_In _ 66). vm_compute. reflexivity.
  Qed.

  Definition reject m (f:list part -> list part) :=
    match resolve defs m with
    | Some c => negb (check_one m (Modelled (names c) (f (design c)) (port c)))
    | None => false
    end.
  Definition stuck p :=
    let d := sw p in
    Part (model p) (Switch.Link (Switch.a d) (Switch.b d) Switch.Resistive) (wnm p) (lnm p).
  Definition change_first (ds:list part) :=
    match ds with [] => [] | d::ds => stuck d::ds end.
  Definition remove_gated (i:nat) (ds:list part) :=
    filter (fun p => match Switch.control (sw p) with
                     | Switch.Mos g _ => negb (Nat.eqb i g) | _ => true end) ds.
  Definition bridge (ds:list part) :=
    Part Poly (Switch.Link 0 1 Switch.Resistive) 480%uint63 45%uint63 :: ds.
  Example short : reject nand2 bridge = true.
  Proof. vm_compute. reflexivity. Qed.
  Example stuck_on : reject nand2 change_first = true.
  Proof. vm_compute. reflexivity. Qed.
  Example missing_input : reject nand2 (remove_gated 2) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example lost_clock : reject ff2 (remove_gated 2) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example lost_data : reject ff4 (remove_gated 3) = true.
  Proof. vm_compute. reflexivity. Qed.
  Example wrong_well :
    fet 2 3 4 vpb (ascii "sky130_fd_pr__nfet_01v8") (ascii "w=420000u") (ascii "l=150000u") = None.
  Proof. vm_compute. reflexivity. Qed.
End DeviceFaults.
