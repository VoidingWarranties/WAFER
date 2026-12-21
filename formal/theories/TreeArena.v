(* SPDX-License-Identifier: Apache-2.0 *)
(* Reference-address implementation of the store. Collection can be
   scheduled independently of the evaluator. Both failed and successful
   commands have to agree, including the value returned to the core. *)
From WAFER Require Export TreeHeap TreeBus.
From Coq Require Import List PeanoNat NArith Bool Lia.
Import ListNotations.
Module TreeArena.
  Import TreeHeap Sapling.
  Local Open Scope N_scope.
  Record arena:=Arena {ram:heap; data:list nat; words:list N}.
  Definition relates a s:=
    stack (ram a) (data a) (TreeStore.data s) /\ words a=TreeStore.words s.
  Definition collect a:=
    let f:=compact (ram a) (data a) in
    Arena (target f) (map (index f) (data a)) (words a).
  Lemma gathered a s:relates a s -> relates (collect a) s.
  Proof. intros [C R]. exact (conj (collection _ _ _ C) R). Qed.
  Definition flag x:=if Nat.eqb x 0 then 0 else 1.
  Definition execute op a:=let h:=ram a in let d:=data a in let r:=words a in
    if op<?128 then match op,d with
    | 0,x::xs=>Some (Arena h xs r,flag x)
    | 1,x::_::xs=>Some (Arena h (x::xs) r,0)
    | 2,x::_=>Some (Arena h (x::d) r,0)
    | 3,_::x::_=>Some (Arena h (x::d) r,0)
    | 4,_::_::x::_=>Some (Arena h (x::d) r,0)
    | 5,x::y::xs=>Some (Arena h (y::x::xs) r,0)
    | 6,x::y::z::xs=>Some (Arena h (y::z::x::xs) r,0)
    | 7,x::xs=>Some (Arena h (fst (lookup h x)::xs) r,0)
    | 8,x::xs=>Some (Arena h (snd (lookup h x)::xs) r,0)
    | 9,x::xs=>if Nat.eqb x 0 then None else
        let p:=lookup h x in Some (Arena h (fst p::snd p::xs) r,0)
    | 10,x::y::xs=>Some (Arena (add h x y) (top h::xs) r,0)
    | 11,x::xs=>if Nat.eqb x 0 then None else
        let p:=lookup h x in Some (Arena h (snd p::xs) r,flag (fst p))
    | 12,_=>match r with
      | []=>None
      | x::rs=>Some (Arena h d rs,x) end
    | _,_=>None end
    else if op<?256 then Some (Arena h d ((op-128)::r),0) else None.
  Definition paired (u:arena*N) (v:TreeStore.store*N):=
    relates (fst u) (fst v) /\ snd u=snd v.
  Lemma iszero h i t:holds h i t -> Nat.eqb i 0=(TreeStore.flag t=?0).
  Proof.
    intro C. rewrite <-(TreeHeap.flag _ _ _ C).
    destruct (Nat.eqb i 0);reflexivity.
  Qed.
  Lemma exact op a s:relates a s ->
    RamPort.both paired (execute op a) (TreeStore.move op s).
  Proof.
    destruct a as [h d r],s as [ts ss]. unfold relates.
    cbn [ram data words TreeStore.data TreeStore.words].
    intros [C <-]. unfold execute,TreeStore.move.
    cbn [ram data words TreeStore.data TreeStore.words].
    destruct (op<?128);[|destruct (op<?256);[exact (conj (conj C eq_refl) eq_refl)|exact I]].
    destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:try solve [destruct d;destruct ts;exact I].
    all: try solve [destruct r;[exact I|exact (conj (conj C eq_refl) eq_refl)]].
    all: inversion C as [|i t is rest H S];subst;try exact I.
    all:try rewrite (iszero _ _ _ H).
    all:try solve [split;[split;[assumption|reflexivity]|apply TreeHeap.flag with h;assumption]].
    all:pose proof (children _ _ _ H) as [A B].
    all:cbn [RamPort.both paired relates fst snd ram data words TreeStore.data TreeStore.words].
    all: try solve [repeat split;repeat first [assumption|constructor]].
    all:try solve [destruct t as [|x y];[exact I|];
      cbn [car cdr] in A,B;
      split;[split;[repeat first [assumption|apply Forall2_cons]|reflexivity]|
        first [exact (TreeHeap.flag _ _ _ A)|reflexivity]]].
    all:inversion S as [|j u js us G D];subst;try exact I.
    all:try solve [split;[split;[repeat first [assumption|apply Forall2_cons|apply node|apply weaken]|reflexivity]|
        reflexivity]].
    all:inversion D as [|k v ks vs J K];subst;try exact I.
    all:split;[split;[repeat first [assumption|apply Forall2_cons]|reflexivity]|reflexivity].
  Qed.
  Definition policy:=N->arena->bool.
  Definition move (gc:policy) op a:=execute op (if gc op a then collect a else a).
  Lemma service gc op a s:relates a s ->
    RamPort.both paired (move gc op a) (TreeStore.move op s).
  Proof.
    intro H. apply exact. destruct (gc op a);[apply gathered|];assumption.
  Qed.
  Definition state (x:TreeBus.slots*arena) (y:TreeBus.slots*TreeStore.store):=
    fst x=fst y /\ relates (snd x) (snd y).
  Definition memory gc:=TreeBus.device (move gc).
  Theorem implements gc:RamPort.refines state (memory gc) TreeBus.memory.
  Proof.
    constructor.
    - intros [m a] [u s] q [E R]. cbn [fst snd] in E,R. subst u.
      cbn [memory TreeBus.memory TreeBus.device Peripheral.read]. unfold TreeBus.probe.
      cbn [fst snd]. destruct (TreeBus.fetch_word m q);[|exact I].
      exact (conj (conj eq_refl R) eq_refl).
    - intros [m a] [u s] q v [E R]. cbn [fst snd] in E,R. subst u.
      cbn [memory TreeBus.memory TreeBus.device Peripheral.write]. unfold TreeBus.commit.
      destruct (Peripheral.region q=?10).
      + destruct (_ && _);[|exact I]. destruct (TreeBus.reply m);[exact I|].
        pose proof (service gc (TreeBus.x2 m) a s R) as H.
        destruct (move _ _ _) as [[b x]|],(TreeStore.move _ _) as [[t y]|];try exact H.
        destruct H as [G K]. cbn [fst snd] in G,K. subst y. exact (conj eq_refl G).
      + destruct (TreeBus.put m q v);[exact (conj eq_refl R)|exact I].
  Qed.
  Definition size a:=N.of_nat (top (ram a)).
  Definition depth a:=N.of_nat (length (data a)+length (words a)).
  Definition usage a:=N.max (size a) (depth a).
  Lemma stack_depth a s:relates a s -> depth a=N.of_nat (TreeStore.depth s).
  Proof.
    intros [V K]. unfold depth,TreeStore.depth. rewrite K,(Forall2_length V). reflexivity.
  Qed.
  Lemma reclaimed a:usage (collect a)<=usage a.
  Proof.
    unfold usage,size,depth,collect. cbn [ram words data]. rewrite map_length.
    apply N.max_le_compat;[|reflexivity]. unfold top.
    unfold compact. pose proof (smaller (ram a) (roots (data a))). lia.
  Qed.
  Lemma grow op a b z:execute op a=Some (b,z) -> size b<=size a+1.
  Proof.
    destruct a as [h d r]. unfold execute. cbn [ram data words].
    destruct (op<?128);[|destruct (op<?256);[|discriminate]].
    2:{ intro G. injection G as <- <-. unfold size. cbn [ram]. lia. }
    destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
      all:repeat match goal with
          | |- context[match ?xs with nil=>_|cons _ _ =>_ end]=>destruct xs
          | |- context[match ?u with O=>_|S _=>_ end] => destruct u
          | |- context[if ?c then _ else _]=>destruct c
          end;try discriminate.
      all:intros H;injection H as <- <-;unfold size,top;cbn [ram add length];lia.
  Qed.
  Theorem bounded gc op a s b z: relates a s -> TreeStore.valid s ->
    move gc op a=Some (b,z) ->
    usage b<=usage a+1 /\ z<128 /\
    exists t,TreeStore.move op s=Some (t,z) /\ relates b t /\ TreeStore.valid t.
  Proof.
    intros R V X. pose proof (service gc op a s R) as H.
    rewrite X in H. destruct (TreeStore.move _ _) as [[t w]|] eqn:E;[|contradiction].
    destruct H as [P Q]. cbn [fst snd] in P,Q. subst w.
    destruct (TreeStore.bounded _ _ _ _ V E) as [W [L B]].
    split;[|exact (conj L (ex_intro _ t (conj eq_refl (conj P W))))].
    unfold move in X. pose proof (grow _ _ _ _ X) as F.
    assert (G:size b<=usage a+1).
    { eapply N.le_trans;[exact F|]. apply N.add_le_mono_r.
      eapply N.le_trans with (usage (if gc op a then collect a else a));[apply N.le_max_l|].
      change (usage (if gc op a then collect a else a)<=usage a).
      destruct (gc op a);[apply reclaimed|reflexivity]. }
    unfold usage in *. apply N.max_lub;[exact G|].
    rewrite (stack_depth _ _ P),(stack_depth _ _ R). lia.
  Qed.
End TreeArena.
