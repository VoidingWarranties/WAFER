(* SPDX-License-Identifier: Apache-2.0 *)
(* Budget checks can be replayed without evaluating any guests.
   The order and bytes must agree with the script later executed. *)
From Sable Require Export TreeLedger RelayWorld.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module RelayFees.
  Import RelayWorld.
  Local Open Scope N_scope.
  Definition bill xs t:=TreeLedger.measured xs (count t) (catalog t) (moves t).
  Definition cost a:=match a with Add _ xs t _=>bill xs t|_=>true end.
  Definition paid xs:=forallb cost xs.
  Definition charge c:=
    Checker (fun b=>bill (source b) (advice b) && load c b) (turn c).
  Lemma same_start c w g k st out:start_guest (charge c) w g k st out=start_guest c w g k st out.
  Proof. reflexivity. Qed.
  Lemma instruction c w a:cost a=true -> next (charge c) w a=next c w a.
  Proof.
    destruct a as [k xs t out| | |];try reflexivity. cbn [cost next].
    intro E. unfold install. cbn [charge load advice source]. rewrite E. reflexivity.
  Qed.
  Lemma sequence c xs:paid xs=true -> forall w,run (charge c) w xs=run c w xs.
  Proof.
    unfold paid. induction xs as [|a xs IH];intros D w;[reflexivity|].
    apply andb_true_iff in D as [H K]. cbn [run]. rewrite (instruction _ _ _ H).
    destruct (next c w a);[now apply IH|reflexivity].
  Qed.
  Theorem checked c w xs:paid xs=true -> check c w xs=true -> check (charge c) w xs=true.
  Proof. intros E. unfold check. now rewrite (sequence _ _ E). Qed.
End RelayFees.
