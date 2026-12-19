(* SPDX-License-Identifier: Apache-2.0 *)
(* Every script starts in a fresh copy of the official spectest
   environment. Check live installation, complete native reductions,
   callbacks and every individual processor clock for the guest. *)
From Sable Require Export RelayClock RelayCases.
From Coq Require Import List NArith Bool.
Import ListNotations.
Module RelayTest.
  Import RelayCases RelayWorld.
  Definition env:=match spectest with Some e=>e|None=>[] end.
  Theorem catalog:spectest=Some env /\ length env=13%nat.
  Proof. vm_compute. now split. Qed.
  Definition ok:=check RelayClock.probe (begin_with env).
  Theorem exports:ok exports_commands=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem elem:ok elem_commands=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem linking:ok linking_commands=true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem imports:ok imports_commands=true.
  Proof. vm_compute. reflexivity. Qed.
End RelayTest.
