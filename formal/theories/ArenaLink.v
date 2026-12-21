(* SPDX-License-Identifier: Apache-2.0 *)
(* Relate a fast boundary to both stacks, the heap and the remaining
   control state. Each stretch has a strictly positive exact duration. *)
From WAFER Require Export ArenaFlow.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaLink.
  Import ArenaWord ArenaHeap ArenaCode.
  Local Open Scope nat_scope.
  Local Notation cap:=TreeProfile.cap.
  Local Notation gc:=TreeProfile.collect.
  Local Notation walk:=(TreeBudget.walk gc cap).
  Definition location p:N:=match p with Fetch=>2 | Return=>96 | Finish=>0 end.
  Definition at_state h q:=TreeArena.Arena h (map num (data q)) (map number (words q)).
  Definition valid h q:=represents h (mem q) /\ allowed (room (mem q))=true /\
    num (height q)=length (data q)+length (words q).
  Definition slack u:=num u+8<high.
  Definition margin h q:=valid h q /\ slack (height q) /\ slack (elapsed q) /\
    (TreeArena.usage (at_state h q)+8<=cap)%N.
  Definition follows h q v:=exists m k,valid m v /\ num (elapsed v)=num (elapsed q)+k /\
    0<k /\ walk k (location (pc q)) (at_state h q)=Some (location (pc v),at_state m v).
  Lemma small:num 2=2 /\ num 3=3 /\ num 4=4 /\ num 5=5 /\ num 6=6 /\ num 7=7.
  Proof. repeat split;reflexivity. Qed.
  Lemma credit u:(u<=?1152921504606846976)%uint63=true -> slack u.
  Proof.
    unfold slack. rewrite before,leb_spec. unfold num.
    pose proof (pos u).
    change ((Uint63.to_Z u<=1152921504606846976)%Z ->
      (Z.of_nat (Z.to_nat (to_Z u)+8)<9223372036854775808)%Z). lia.
  Qed.
  Lemma depth u:(u<=?1048576)%uint63=true -> (natural u+8<=cap)%N /\ slack u.
  Proof.
    intro G. split.
    - apply N2Z.inj_le. rewrite N2Z.inj_add,unsigned. apply leb_spec in G.
      change (to_Z u+8<=8388608)%Z. change (to_Z u<=1048576)%Z in G. lia.
    - apply credit. apply leb_spec. apply leb_spec in G. eapply Z.le_trans;[exact G|].
      change (1048576<=1152921504606846976)%Z. lia.
  Qed.
  Lemma limit u:allowed u=true -> (natural u+8<=cap)%N.
  Proof.
    unfold allowed. rewrite andb_true_iff,leb_spec. intros [_ G].
    apply N2Z.inj_le. rewrite N2Z.inj_add,unsigned. change (to_Z u+8<=8388608)%Z.
    change (to_Z u<=4194303)%Z in G. lia.
  Qed.
  Local Opaque num high TreeProfile.cap.
  Lemma enough h q:valid h q -> safe q=true -> margin h q.
  Proof.
    intros V E. split;[exact V|]. apply andb_true_iff in E as [H C].
    destruct (depth _ H) as [K L]. split;[exact L|]. split;[now apply credit|].
    destruct V as [[B [S0 _]] [G J]]. pose proof (limit _ G) as G0.
    unfold TreeArena.usage,TreeArena.depth,TreeArena.size,at_state.
    cbn [TreeArena.data TreeArena.words TreeArena.ram].
    rewrite !map_length,<-B,<-J. rewrite <-same_nat in K,G0. lia.
  Qed.
  Lemma stretch h q v m k:margin h q -> 0<k<=8 ->
    valid m v -> num (elapsed v)=num (elapsed q)+k ->
    ArenaFlow.block k (location (pc q)) (at_state h q)=Some (location (pc v),at_state m v) ->
    follows h q v.
  Proof.
    intros [_ [_ [_ L]]] H G C K. exists m,k. split;[exact G|].
    split;[exact C|]. split;[lia|]. now rewrite ArenaFlow.bounded by lia.
  Qed.
End ArenaLink.
