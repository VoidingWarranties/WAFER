(* SPDX-License-Identifier: Apache-2.0 *)
(* Pop the actual continuation word and replay its straight-line code.
   Calls and binds allocate only after permuting the physical roots. *)
From WAFER Require Export ArenaFetch ArenaAlloc.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaReturn.
  Import ArenaWord ArenaHeap ArenaCode ArenaLink.
  Local Open Scope nat_scope.
  Local Opaque num high ArenaCode.alloc ArenaHeap.lookup.
  Local Notation block:=ArenaFlow.block.
  Local Notation st:=TreeArena.Arena.
  Local Notation gc:=TreeProfile.collect.
  Lemma combine a b:TreeArena.move gc 10 a=Some (b,0%N) ->
    block 1 48 a=Some (96%N,b).
  Proof.
    intro E. cbn [ArenaFlow.block].
    change (match TreeArena.move gc 10 a with
      | Some (u,z)=>if TreeControl.small 48 z && (negb (N.eqb (TreeControl.next 48 z) 0) || true)
        then Some (TreeControl.next 48 z,u) else None
      | None=>None end=Some (96%N,b)). now rewrite E.
  Qed.
  Lemma combine_bind a g k f ts rs:TreeArena.move gc 10 a=Some (st g (k::f::ts) rs,0%N) ->
    block 2 54 a=Some (2%N,st g (f::k::ts) rs).
  Proof.
    intro E. cbn [ArenaFlow.block].
    change (match TreeArena.move gc 10 a with
      | Some (u,z)=>if TreeControl.small 54 z && (negb (N.eqb (TreeControl.next 54 z) 0) || false)
        then block 1 (TreeControl.next 54 z) u else None
      | None=>None end=Some (2%N,st g (f::k::ts) rs)). now rewrite E.
  Qed.
  Lemma choose h b x y ds rs:represents h b ->
    block 3 96 (st h (num x::num y::ds) (6%N::rs))=
    Some (2%N,st h (num (if (x=?0)%uint63 then fst (lookup b y) else snd (lookup b y))::ds) rs).
  Proof.
    intro B. rewrite num_eqb,zero. destruct (num x);cbn [Nat.eqb].
    - rewrite (ArenaHeap.left h b y B). reflexivity.
    - rewrite (ArenaHeap.right h b y B). reflexivity.
  Qed.
  Ltac update G h n B V :=
    eapply (stretch _ _ _ h n G);[lia| | |];
    [split;[exact B|split;[exact V|]];cbn [height data words length];ArenaFetch.counts
    |cbn [elapsed];ArenaFetch.counts
    |unfold at_state;cbn [map number data words pc location]].
  Theorem issued h b ds rs a n v:
    margin h (State Return b ds rs a n) -> leave b ds rs a n=Some v ->
    follows h (State Return b ds rs a n) v.
  Proof.
    intro G. pose proof G as [[B [V H]] [D [K _]]].
    unfold slack in D,K. cbn [height elapsed data words mem] in *.
    destruct rs as [|t rs];[discriminate|]. cbn [length] in H. destruct t;cbn [leave].
    - injection 1 as <-. update G h 1 B V. reflexivity.
    - destruct ds as [|x xs];[discriminate|]. destruct (lookup b x) as [l r] eqn:U.
      injection 1 as <-. cbn [length] in H. update G h 2 B V.
      pose proof (ArenaHeap.left h b x B) as L. rewrite U in L. cbn [fst] in L. now rewrite L.
    - destruct ds as [|x xs];[discriminate|]. destruct (lookup b x) as [l r] eqn:U.
      injection 1 as <-. cbn [length] in H. update G h 2 B V.
      pose proof (ArenaHeap.right h b x B) as L. rewrite U in L. cbn [snd] in L. now rewrite L.
    - destruct ds as [|x [|y [|z xs]]];try discriminate.
      cbn [jump]. injection 1 as <-. cbn [length] in H. update G h 3 B V. reflexivity.
    - destruct ds as [|x [|y [|z xs]]];try discriminate.
      unfold bind. destruct (alloc _ _) as [[[u i] [|f ts]]|] eqn:U;try discriminate.
      injection 1 as <-. destruct (ArenaAlloc.applied _ _ _ _ _ _ B V U) as [m [T [L [J Y]]]].
      cbn [length] in H,J. update G m 5 T L.
      exact (combine_bind _ _ _ _ _ _ (Y (map number rs))).
    - destruct ds as [|x [|y [|z xs]]];try discriminate.
      cbn [jump]. injection 1 as <-. cbn [length] in H. update G h 3 B V. reflexivity.
    - destruct ds as [|x [|y xs]];try discriminate. destruct (lookup b y) as [l r] eqn:U.
      injection 1 as <-. cbn [length] in H. update G h 3 B V.
      pose proof (choose h b x y (map num xs) (map number rs) B) as A0.
      rewrite U in A0. exact A0.
    - destruct ds as [|x [|y xs]];try discriminate.
      destruct (alloc _ _) as [[[u i] ts]|] eqn:U;try discriminate.
      injection 1 as <-. destruct (ArenaAlloc.applied _ _ _ _ _ _ B V U) as [m [T [L [J Y]]]].
      cbn [length] in H,J. update G m 3 T L.
      exact (combine _ _ (Y (map number rs))).
    - destruct ds as [|x [|y xs]];try discriminate.
      unfold bind. destruct (alloc _ _) as [[[u i] [|f ts]]|] eqn:U;try discriminate.
      injection 1 as <-. destruct (ArenaAlloc.applied _ _ _ _ _ _ B V U) as [m [T [L [J Y]]]].
      cbn [length] in H,J. update G m 6 T L.
      cbn [map] in Y. rewrite (ArenaHeap.left h b y B) in Y.
      exact (combine_bind _ _ _ _ _ _ (Y (map number rs))).
  Qed.
End ArenaReturn.
