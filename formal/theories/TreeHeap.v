(* SPDX-License-Identifier: Apache-2.0 *)
(* The stack store uses one address per reference, including shared
   subtrees. The heap is newest first, with implicit address zero.
   Allocation strictly increases the index. No pointer arithmetic wraps. *)
From Sable Require Export TreeStore.
From Coq Require Import List PeanoNat NArith Bool Lia.
Import ListNotations.
Module TreeHeap.
  Import Sapling.
  Local Open Scope nat_scope.
  Definition heap:=list (nat*nat).
  Definition top (h:heap):=S (length h).
  Definition add (h:heap) l r:=(l,r)::h.
  Fixpoint lookup (h:heap) i:=match h with
    | []=>(0,0)
    | e::xs=>if Nat.eqb i (top xs) then e else lookup xs i end.
  Inductive holds:heap->nat->tree->Prop:=
    | leaf:holds [] 0 T
    | keep h i t l r:holds h i t -> holds (add h l r) i t
    | node h l r x y:holds h l x -> holds h r y -> holds (add h l r) (top h) (P x y).
  Lemma range h i t:holds h i t -> i<=length h.
  Proof.
    intro H. induction H;unfold top,add;cbn [length];lia.
  Qed.
  Lemma zero h:holds h 0 T.
  Proof. induction h as [|[l r] h IH];constructor;assumption. Qed.
  Lemma flag h i t:holds h i t -> (if Nat.eqb i 0 then 0%N else 1%N)=TreeStore.flag t.
  Proof. intro H. induction H;[reflexivity|assumption|reflexivity]. Qed.
  Lemma children h i t:holds h i t ->
    holds h (fst (lookup h i)) (car t) /\ holds h (snd (lookup h i)) (cdr t).
  Proof.
    intro H. induction H as [|h i t l r K [A B]|h l r x y A _ B _].
    - split;constructor.
    - assert (E:Nat.eqb i (top h)=false).
      { apply Nat.eqb_neq. unfold top. pose proof (range _ _ _ K). lia. }
      unfold add. cbn [lookup]. rewrite E. split;constructor;assumption.
    - unfold add. cbn [lookup]. rewrite Nat.eqb_refl.
      split;apply keep;assumption.
  Qed.
  Definition stack h:=Forall2 (holds h).
  Lemma weaken h is ts l r:stack h is ts -> stack (add h l r) is ts.
  Proof.
    intro K. induction K;constructor;[apply keep|];assumption.
  Qed.
  (* One descending marking pass followed by an ascending copy
     pass. Relocation is read at the old address, not at the new one. *)
  Definition mark:=(nat->bool).
  Record relocation:=Move {target:heap; index:nat->nat}.
  Definition push p k l r:=Move
    (add (target p) (index p l) (index p r))
    (fun j=>if Nat.eqb j k then top (target p) else index p j).
  Definition include (live:mark) l r:mark:=fun j=>Nat.eqb j l || Nat.eqb j r || live j.
  Fixpoint pack h (live:mark):relocation:=match h with
    | []=>Move [] (fun _=>0)
    | (l,r)::xs=>if live (top xs) then
        push (pack xs (include live l r)) (top xs) l r else pack xs live end.
  Lemma smaller h live:length (target (pack h live))<=length h.
  Proof.
    revert live. induction h as [|[l r] h IH];intro live;[reflexivity|].
    cbn [pack]. destruct (live (top h)).
    - cbn [push target add length]. now apply le_n_S.
    - cbn [length]. apply le_S,IH.
  Qed.
  Theorem relocate h i t:holds h i t ->
    forall live:mark,live i=true ->
    holds (target (pack h live)) (index (pack h live) i) t.
  Proof.
    intro H. induction H as [|h i t l r K IH|h l r x y X IX Y IY];intros live I0.
    - exact leaf.
    - unfold add. cbn [pack]. destruct (live (top h));[|exact (IH _ I0)].
      cbn [push index target].
      assert (E:Nat.eqb i (top h)=false).
      { apply Nat.eqb_neq. unfold top. pose proof (range _ _ _ K). lia. }
      rewrite E. apply keep,IH. unfold include. now rewrite I0,orb_true_r.
    - unfold add. cbn [pack]. rewrite I0. cbn [push target index]. rewrite Nat.eqb_refl.
      apply node;[apply IX|apply IY];unfold include;rewrite Nat.eqb_refl;destruct (Nat.eqb r l);reflexivity.
  Qed.
  Definition roots (is:list nat):mark:=fun j=>existsb (Nat.eqb j) is.
  Definition compact h is:=pack h (roots is).
  Lemma visit h is ts:stack h is ts -> forall live:mark,
    (forall j,In j is->live j=true) ->
    stack (target (pack h live)) (map (index (pack h live)) is) ts.
  Proof.
    intro C. induction C as [|i t is ts V S IH];intros live K;constructor.
    - apply relocate;[exact V|apply K;now left].
    - apply IH. intros. apply K. now right.
  Qed.
  Theorem collection h is ts:stack h is ts ->
    stack (target (compact h is)) (map (index (compact h is)) is) ts.
  Proof.
    intro V. apply visit;[exact V|]. intros j K. unfold roots.
    apply existsb_exists. exists j. now rewrite Nat.eqb_refl.
  Qed.
End TreeHeap.
