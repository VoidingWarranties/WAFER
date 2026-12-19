(* SPDX-License-Identifier: Apache-2.0 *)
(* The collector runs at the same instants as in the quota model.
   Relate all roots before executing the allocation itself. *)
From Sable Require Export ArenaLink.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaAlloc.
  Import ArenaWord ArenaHeap ArenaCode.
  Local Open Scope nat_scope.
  Local Opaque high num.
  Local Notation st:=TreeArena.Arena.
  Local Notation gc:=TreeProfile.collect.
  Lemma trigger h b ds rs:represents h b ->
    gc 10 (st h ds rs)=collect b.
  Proof.
    intros [N _]. unfold TreeProfile.collect,TreeArena.size,collect. cbn [TreeArena.ram].
    rewrite <-N,same_nat,!boolean,unsigned_mod. reflexivity.
  Qed.
  Definition selected h ds rs:=
    let a:=st h ds rs in if gc 10 a then TreeArena.collect a else a.
  Lemma reserving h b ds u xs:represents h b -> allowed (room b)=true ->
    reserve b ds=(u,xs) ->
    exists k,represents k u /\ room u=room b /\ length xs=length ds /\
      forall rs,selected h (map num ds) rs=st k (map num xs) rs.
  Proof.
    intros B V. unfold reserve. destruct (collect b) eqn:C.
    - injection 1 as <- <-. destruct (ArenaCopy.correct _ _ ds V B) as [E [R _]].
      exists (TreeHeap.target (TreeHeap.compact h (map num ds))).
      split;[exact E|]. split;[exact R|]. split;[apply map_length|].
      intro rs. unfold selected. rewrite (trigger _ _ _ _ B),C,(ArenaCopy.roots _ _ _ V B).
      reflexivity.
    - injection 1 as <- <-. exists h. split;[exact B|].
      split;[reflexivity|]. split;[reflexivity|].
      intro rs. unfold selected. now rewrite (trigger _ _ _ _ B),C.
  Qed.
  Lemma applied h b ds u k ts:represents h b -> allowed (room b)=true ->
    alloc b ds=Some (u,k,ts) ->
    exists m,represents m u /\ allowed (room u)=true /\ length ds=S (S (length ts)) /\
      forall rs,TreeArena.move gc 10 (st h (map num ds) rs)=
        Some (st m (num k::map num ts) rs,0%N).
  Proof.
    intros B V. unfold alloc. destruct (reserve b ds) as [t ys] eqn:E.
    destruct (fits t) eqn:F;[|discriminate].
    destruct ys as [|x [|y ys]];try discriminate. injection 1 as <- <- <-.
    destruct (reserving _ _ _ _ _ B V E) as [g [P [Y [L U]]]].
    exists (TreeHeap.add g (num x) (num y)).
    split;[exact (ArenaHeap.append _ _ _ _ P F)|]. split;[now rewrite size,Y|].
    split;[exact (eq_sym L)|]. intro rs.
    unfold TreeArena.move. fold (selected h (map num ds) rs). rewrite U,(proj1 P). reflexivity.
  Qed.
End ArenaAlloc.
