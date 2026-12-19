(* SPDX-License-Identifier: Apache-2.0 *)
(* Bad terminal maps, malformed logic and an empty proof all fail
   independently of the build scripts. *)
From Sable Require Import GuardCheck GuardData.
From Coq Require Import List Uint63.
Import ListNotations.
Module GuardFaults.
  Local Open Scope uint63_scope.
  Definition original:=GuardFile.chip.
  Definition variant gs ports:=Aiger.Net 87 180 132 gs ports.
  Definition gates:=Aiger.gates original.
  Definition ports:=Aiger.terminals original.
  Definition flip k xs:=
    firstn k xs++[(nth k xs 0) lxor 1]++skipn (S k) xs.
  Definition bad k:=variant gates (flip k ports).
  Definition checked w:=Cut.compare (Aiger.execute GuardCheck.backend w GuardCheck.source)
    GuardCheck.mapped.
  Example reset : Aiger.valid (bad 190)=true /\ checked (bad 190)=false.
  Proof. vm_compute. now split. Qed.
  Example byte : checked (bad 180)=false.
  Proof. vm_compute. reflexivity. Qed.
  Example phase : checked (bad 50)=false.
  Proof. vm_compute. reflexivity. Qed.
  Example permission : checked (bad 206)=false.
  Proof. vm_compute. reflexivity. Qed.
  Example swapped : checked (variant gates
    (nth 1 ports 0::hd 0 ports::skipn 2 ports))=false.
  Proof. vm_compute. reflexivity. Qed.
  Example cyclic : Aiger.valid (variant ((536,1)::tl gates) ports)=false.
  Proof. vm_compute. reflexivity. Qed.
  Example absent : Compare.check GuardCheck.graph GuardCheck.gold GuardCheck.mapped
    GuardData.mismatch (Resolution.Cert 1 [] 0)=false.
  Proof. vm_compute. reflexivity. Qed.
End GuardFaults.
