(* SPDX-License-Identifier: Apache-2.0 *)
(* Dedicated tree-loader guard. No mutable globals in this boot
   image. Permit the storage mailbox only on an eight-byte transfer
   to slot zero in the private bank. The guest policy is identical. *)
From Sable Require Export Protection.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Peripheral.
Module TreePermit.
  Local Open Scope N_scope.
  Definition allowed (boot:bool) wr q:=
    let wide:=N.of_nat (size q)=?8 in
    if boot then match region q with
    | 5=>false
    | 10=>wide && (address q=?0)
    | _=>Protection.allowed true wr q end
    else Protection.allowed false wr q.
  Definition limited {M} boot (io:port M) :=
    Port M (fun m q=>if allowed boot false q then read io m q else None)
      (fun m q v=>if allowed boot true q then write io m q v else None).
  Theorem mailbox wr q:region q=10 ->
    (allowed true wr q=true <-> size q=8%nat /\ address q=0).
  Proof.
    intro H. unfold allowed. rewrite H. cbn [negb orb].
    rewrite andb_true_iff,!N.eqb_eq. lia.
  Qed.
  Theorem closed wr q:region q=5 -> allowed true wr q=false.
  Proof. intro H. unfold allowed. now rewrite H. Qed.
  Theorem guest {A} (io:port A):limited false io=Protection.limited false io.
  Proof. reflexivity. Qed.
End TreePermit.
