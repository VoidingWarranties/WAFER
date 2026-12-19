(* SPDX-License-Identifier: Apache-2.0 *)
(* A short uninterrupted stretch of evaluator commands. Leave a fixed
   margin for the few temporary cells needed inside each stretch. *)
From Sable Require Export ArenaCode TreeProfile.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaFlow.
  Import TreeControl TreeArena.
  Local Open Scope N_scope.
  Local Notation cap:=TreeProfile.cap.
  Local Notation gc:=TreeProfile.collect.
  Local Notation walk:=(TreeBudget.walk gc cap).
  Lemma change op a b z:execute op a=Some (b,z) -> usage b<=usage a+1.
  Proof.
    destruct a as [h d r]. unfold execute. cbn [ram data words].
    destruct (op<?128);[|destruct (op<?256);[|discriminate]].
    2:{ injection 1 as <- <-. unfold usage,size,depth. cbn [ram data words length]. lia. }
    destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:repeat match goal with
      | |- context[match ?xs with nil=>_|cons _ _ =>_ end]=>destruct xs
      | |- context[if ?c then _ else _]=>destruct c
      end;try discriminate.
    all:injection 1 as <- <-;unfold usage,size,depth,TreeHeap.top;
      cbn [ram data words TreeHeap.add length];lia.
  Qed.
  Lemma motion op a b z:move gc op a=Some (b,z) -> usage b<=usage a+1.
  Proof.
    unfold move. intro H. pose proof (change _ _ _ _ H) as E.
    destruct (gc op a);[|exact E]. eapply N.le_trans;[exact E|].
    apply N.add_le_mono_r. unfold usage,size,depth,TreeArena.collect. cbn [ram words data].
    rewrite map_length. apply N.max_le_compat;[|reflexivity].
    unfold TreeHeap.top,TreeHeap.compact.
    pose proof (TreeHeap.smaller (ram a) (TreeHeap.roots (data a))). lia.
  Qed.
  Fixpoint block fuel k a:option (N*arena):=match fuel with
    | O=>Some (k,a)
    | S n=>if active k then
      match move gc (instruction k) a with
      | Some (b,z)=>let j:=next k z in
        if small k z && (negb (j=?0) || Nat.eqb n O) then block n j b else None
      | _=>None end else None end.
  Local Opaque move usage instruction active next small TreeProfile.cap.
  Theorem bounded n k a:usage a+N.of_nat n<=cap -> walk n k a=block n k a.
  Proof.
    revert k a. induction n as [|n IH];intros k a H;[reflexivity|].
    cbn [TreeBudget.walk block]. destruct (active k);[|reflexivity].
    unfold TreeBudget.store. destruct (move _ _ _) as [[b z]|] eqn:W;[|reflexivity].
    pose proof (motion _ _ _ _ W). rewrite Nat2N.inj_succ in H.
    rewrite (proj2 (N.leb_le (usage b) cap) ltac:(lia)).
    destruct (_ && _);[apply IH;lia|reflexivity].
  Qed.
End ArenaFlow.
