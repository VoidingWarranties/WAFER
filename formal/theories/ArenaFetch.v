(* SPDX-License-Identifier: Apache-2.0 *)
(* Match the three bit tests and the opcode-specific suffix against
   the actual dispatch table. A null intermediate pair is rejected. *)
From WAFER Require Export ArenaLink.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaFetch.
  Import TreeControl ArenaWord ArenaHeap ArenaCode ArenaLink.
  Local Open Scope N_scope.
  Local Opaque num high.
  Local Notation block:=ArenaFlow.block.
  Local Notation st:=TreeArena.Arena.
  Definition start t:=match t with Env=>16|Lit=>18|Left=>20|Right=>22
    |Pair=>24|Bind=>26|App=>28|Test=>30 end.
  Lemma bit k lo hi h b p a i ds rs n:
    active k=true -> dispatch k=(11,lo,hi) -> k<>96 -> lo<>0 -> hi<>0 ->
    represents h b -> (p=?0)%uint63=false -> lookup b p=(a,i) ->
    block (S n) k (st h (num p::ds) rs)=
      block n (if (a=?0)%uint63 then lo else hi) (st h (num i::ds) rs).
  Proof.
    intros K D J L R [_ [_ B]] Z E.
    specialize (B p). rewrite E in B. unfold decode in B. cbn [fst snd] in B.
    assert (T:(k=?ret)=false) by (apply N.eqb_neq;exact J).
    rewrite num_eqb,zero in Z.
    cbn [ArenaFlow.block]. rewrite K.
    unfold instruction,TreeArena.move,TreeProfile.collect. rewrite D.
    change (match TreeArena.execute 11 (st h (num p::ds) rs) with
      | Some (b,z)=>let j:=next k z in
        if TreeControl.small k z && (negb (j=?0) || Nat.eqb n O) then block n j b else None
      | None=>None end=block n (if (a=?0)%uint63 then lo else hi) (st h (num i::ds) rs)).
    unfold TreeArena.execute. cbn [TreeArena.data TreeArena.ram TreeArena.words].
    rewrite (eq_refl true : (11<?128)=true),Z,<-B. cbn [fst snd]. unfold TreeArena.flag,TreeControl.small,next.
    rewrite !T,D,num_eqb,zero. destruct (Nat.eqb (num a) 0); cbn [fst snd N.eqb].
    - rewrite (proj2 (N.eqb_neq lo _) L). reflexivity.
    - rewrite (proj2 (N.eqb_neq hi _) R). reflexivity.
  Qed.
  Lemma decode h b p t k ds rs n:represents h b -> fetch b p=Some (t,k) ->
    block (S (S (S n))) 2 (st h (num p::ds) rs)=block n (start t) (st h (num k::ds) rs).
  Proof.
    intro B. unfold fetch. destruct (lookup b p) as [a i] eqn:X.
    destruct (lookup b i) as [c j] eqn:Y. destruct (lookup b j) as [d u] eqn:Z.
    destruct ((p=?0)||(i=?0)||(j=?0))%uint63 eqn:K;[discriminate|].
    injection 1 as <- <-. rewrite !orb_false_iff in K. destruct K as [[P I] J].
    rewrite (bit 2 4 6 _ _ _ _ _ _ _ _ eq_refl eq_refl ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) B P X).
    destruct (a=?0)%uint63.
    all:match goal with |- block _ ?q _=_ =>
      let l:=eval vm_compute in (snd (fst (dispatch q))) in
      let r:=eval vm_compute in (snd (dispatch q)) in
      rewrite (bit q l r _ _ _ _ _ _ _ _ eq_refl eq_refl ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) B I Y) end.
    all:destruct (c=?0)%uint63.
    all:match goal with |- block _ ?q _=_ =>
      let l:=eval vm_compute in (snd (fst (dispatch q))) in
      let r:=eval vm_compute in (snd (dispatch q)) in
      rewrite (bit q l r _ _ _ _ _ _ _ _ eq_refl eq_refl ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) B J Z) end.
    all:destruct (d=?0)%uint63;reflexivity.
  Qed.
  Lemma split_pair h b k s l r ds rs:represents h b ->
    (k=?0)%uint63=false -> lookup b k=(l,r) ->
    block 3 32 (st h (num k::s::ds) rs)=
      Some (2,st h (num l::s::num r::s::ds) rs).
  Proof.
    intros [_ [_ M]] B E. specialize (M k). rewrite E in M. unfold ArenaHeap.decode in M.
    cbn [fst snd] in M. rewrite num_eqb,zero in B.
    change (match TreeArena.execute 9 (st h (num k::s::ds) rs) with
      | Some (a,z)=>if TreeControl.small 32 z && (negb (next 32 z=?0) || false)
        then block 2 (next 32 z) a else None
      | None=>None end=Some (2,st h (num l::s::num r::s::ds) rs)).
    unfold TreeArena.execute. cbn [TreeArena.data TreeArena.ram TreeArena.words].
    rewrite (eq_refl true:(9<?128)=true),B,<-M. reflexivity.
  Qed.
  Lemma drop h k ds rs:block 1 16 (st h (k::ds) rs)=Some (96,st h ds rs).
  Proof. destruct k;reflexivity. Qed.
  Local Open Scope nat_scope.
  Ltac counts :=
    let T:=fresh in let W:=fresh in let X:=fresh in
    let Y:=fresh in let V:=fresh in let J:=fresh in
    destruct ArenaLink.small as [T [W [X [Y [V J]]]]];
    repeat rewrite ?plus,?minus by (rewrite ?one,?T,?W,?X,?Y,?V,?J;lia);
    rewrite ?one,?T,?W,?X,?Y,?V,?J;lia.
  Ltac update G h n B V R :=
    eapply (stretch _ _ _ h n G);[lia| | |];
    [split;[exact B|split;[exact V|]];cbn [height data words length];counts
    |cbn [elapsed];counts
    |unfold at_state;cbn [map data words pc location];rewrite (decode _ _ _ _ _ _ _ _ B R)].
  Theorem issued h b ds rs a n v:
    margin h (State Fetch b ds rs a n) -> enter b ds rs a n=Some v ->
    follows h (State Fetch b ds rs a n) v.
  Proof.
    intro G. pose proof G as [[B [V H]] [D [K _]]].
    unfold slack in D,K. cbn [height elapsed data words mem] in *.
    destruct ds as [|p [|s ds]];[discriminate|discriminate|].
    cbn [enter]. cbn [length] in H.
    destruct (fetch b p) as [[t k]|] eqn:R;[|discriminate].
    destruct t.
    5-8:destruct (k=?0)%uint63 eqn:J;[discriminate|];destruct (lookup b k) as [l r] eqn:E.
    all:injection 1 as <-.
    1-4:update G h 4 B V R;first [reflexivity|apply drop].
    all:update G h 7 B V R;exact (split_pair _ _ _ (num s) _ _ _ _ B J E).
  Qed.
End ArenaFetch.
