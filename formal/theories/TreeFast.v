(* SPDX-License-Identifier: Apache-2.0 *)
(* Constant-time usage counters and indexed reads. A proof against
   the list machine covers every command, including illegal ones. *)
From Sable Require Export TreeCache TreeBudget.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeFast.
  Local Open Scope N_scope.
  Record state:=State {mem:TreeCache.memory;data:list nat;words:list N;depth:nat}.
  Definition indexed a b:=
    TreeCache.indexed (mem a) (TreeArena.ram b) /\
    data a=TreeArena.data b /\ words a=TreeArena.words b /\
    depth a=(length (TreeArena.data b)+length (TreeArena.words b))%nat.
  Definition size a:=N.of_nat (TreeCache.next (mem a)).
  Definition usage a:=N.max (size a) (N.of_nat (depth a)).
  Lemma measure a b:indexed a b ->
    size a=TreeArena.size b /\ usage a=TreeArena.usage b.
  Proof.
    intros [[_ [C _]] [_ [_ D]]]. unfold usage,size. now rewrite C,D.
  Qed.
  Definition load a:=State (TreeCache.load (TreeArena.ram a))
    (TreeArena.data a) (TreeArena.words a)
    (length (TreeArena.data a)+length (TreeArena.words a)).
  Theorem loaded a:indexed (load a) a.
  Proof. split;[apply TreeCache.loaded|]. now repeat split. Qed.
  Definition collect a:=
    let f:=TreeCache.collect (mem a) (data a) in
    State (TreeCache.destination f) (map (TreeCache.address f) (data a)) (words a) (depth a).
  Lemma collected a b:indexed a b -> indexed (collect a) (TreeArena.collect b).
  Proof.
    intros [A [B [C D]]]. unfold collect,indexed,TreeArena.collect. rewrite B.
    destruct (TreeCache.collection _ _ (TreeArena.data b) A) as [K L].
    cbn [mem data words depth TreeArena.ram TreeArena.data TreeArena.words].
    split;[exact K|]. split;[apply map_ext,L|]. now rewrite map_length.
  Qed.
  Definition execute op a:=let h:=mem a in let d:=data a in let r:=words a in let n:=depth a in
    if op<?128 then match op,d with
    | 0,x::xs=>Some (State h xs r (Nat.pred n),TreeArena.flag x)
    | 1,x::_::xs=>Some (State h (x::xs) r (Nat.pred n),0)
    | 2,x::_=>Some (State h (x::d) r (S n),0)
    | 3,_::x::_=>Some (State h (x::d) r (S n),0)
    | 4,_::_::x::_=>Some (State h (x::d) r (S n),0)
    | 5,x::y::xs=>Some (State h (y::x::xs) r n,0)
    | 6,x::y::z::xs=>Some (State h (y::z::x::xs) r n,0)
    | 7,x::xs=>Some (State h (fst (TreeCache.read h x)::xs) r n,0)
    | 8,x::xs=>Some (State h (snd (TreeCache.read h x)::xs) r n,0)
    | 9,x::xs=>if Nat.eqb x 0 then None else
        let p:=TreeCache.read h x in Some (State h (fst p::snd p::xs) r (S n),0)
    | 10,x::y::xs=>Some (State (TreeCache.push h (x,y)) (TreeCache.next h::xs) r (Nat.pred n),0)
    | 11,x::xs=>if Nat.eqb x 0 then None else
        let p:=TreeCache.read h x in Some (State h (snd p::xs) r n,TreeArena.flag (fst p))
    | 12,_=>match r with
      | []=>None
      | x::rs=>Some (State h d rs (Nat.pred n),x) end
    | _,_=>None end
    else if op<?256 then Some (State h d ((op-128)::r) (S n),0) else None.
  Definition pair (a:state*N) (b:TreeArena.arena*N):=indexed (fst a) (fst b) /\ snd a=snd b.
  Theorem exact op a b:indexed a b ->
    RamPort.both pair (execute op a) (TreeArena.execute op b).
  Proof.
    destruct a as [m d r n],b as [h ds rs].
    intros [A [B [C D]]]. cbn [mem data words depth TreeArena.ram TreeArena.data TreeArena.words]
      in A,B,C,D. subst ds rs n. unfold execute,TreeArena.execute.
    cbn [mem data words depth TreeArena.ram TreeArena.data TreeArena.words].
    destruct A as [X [Y Z]]. assert (A:TreeCache.indexed m h) by (now split).
    destruct (op<?128).
    2:{ destruct (op<?256);[|exact I]. split;[split;[exact A|]|reflexivity].
        cbn [fst data words depth TreeArena.data TreeArena.words length]. repeat split;lia. }
    destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:try solve [destruct d;exact I].
    all:try solve [destruct r;[exact I|];split;[split;[exact A|]|reflexivity];
      cbn [fst data words depth TreeArena.data TreeArena.words length];repeat split;lia].
    all:destruct d as [|x d];try exact I.
    all:try rewrite Z;try rewrite Y.
    all:try destruct (Nat.eqb x 0);try exact I.
    all:try solve [exact (conj (conj A (conj eq_refl (conj eq_refl eq_refl))) eq_refl)].
    all:destruct d as [|y d];try exact I.
    all:try rewrite Y.
    all:try solve [exact (conj (conj A (conj eq_refl (conj eq_refl eq_refl))) eq_refl)].
    all:try solve [split;[split;[apply TreeCache.added,A|now repeat split]|reflexivity]].
    all:destruct d as [|z d];try exact I.
    all:exact (conj (conj A (conj eq_refl (conj eq_refl eq_refl))) eq_refl).
  Qed.
  Definition policy:=N->N->bool.
  Definition choose (p:policy) op a:=p op (TreeArena.size a).
  Definition limit (p:policy) cap op a:=
    match execute op (if p op (size a) then collect a else a) with
    | Some (b,z)=>if usage b<=?cap then Some (b,z) else None
    | None=>None end.
  Theorem bounded p cap op a b:indexed a b ->
    RamPort.both pair (limit p cap op a) (TreeBudget.store (choose p) cap op b).
  Proof.
    intro A. unfold limit,TreeBudget.store,TreeArena.move,choose.
    rewrite (proj1 (measure _ _ A)).
    set (x:=p op (TreeArena.size b)).
    pose proof (exact op (if x then collect a else a)
      (if x then TreeArena.collect b else b)
      ltac:(destruct x;[apply collected|];assumption)) as E.
    destruct (execute _ _) as [[c z]|],(TreeArena.execute _ _) as [[d w]|];try contradiction;[|exact I].
    destruct E as [V L]. cbn [fst snd] in V,L.
    rewrite (proj2 (measure _ _ V)). destruct (_<=?cap);[exact (conj V L)|exact I].
  Qed.
  Definition relate (a:TreeBus.slots*state) (b:TreeBus.slots*TreeArena.arena):=
    fst a=fst b /\ indexed (snd a) (snd b).
  Definition device p cap:=TreeBus.device (limit p cap).
  Theorem implements p cap:RamPort.refines relate (device p cap)
    (TreeBus.device (TreeBudget.store (choose p) cap)).
  Proof.
    constructor.
    - intros [m a] [u s] q [E R]. cbn [fst snd] in E,R. subst u.
      cbn [device TreeBus.device Peripheral.read]. unfold TreeBus.probe.
      cbn [fst snd]. destruct (TreeBus.fetch_word m q);[|exact I].
      exact (conj (conj eq_refl R) eq_refl).
    - intros [m a] [u s] q v [E R]. cbn [fst snd] in E,R. subst u.
      cbn [device TreeBus.device Peripheral.write]. unfold TreeBus.commit.
      destruct (Peripheral.region q=?10).
      + destruct (_ && _);[|exact I]. destruct (TreeBus.reply m);[exact I|].
        pose proof (bounded p cap (TreeBus.x2 m) a s R) as H.
        destruct (limit _ _ _ _) as [[b x]|],(TreeBudget.store _ _ _ _) as [[t y]|];try exact H.
        destruct H as [G K]. cbn [fst snd] in G,K. subst y. exact (conj eq_refl G).
      + destruct (TreeBus.put m q v);[exact (conj eq_refl R)|exact I].
  Qed.
End TreeFast.
