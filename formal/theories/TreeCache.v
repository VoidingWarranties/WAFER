(* SPDX-License-Identifier: Apache-2.0 *)
(* An indexed heap with tail-recursive two-pass collection. The
   specification keeps only a list. Both implementations assign the
   same address to every retained pair, not just the same root value. *)
From Sable Require Export TreeHeap IndexRam.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeCache.
  Import IndexRam.
  Local Open Scope nat_scope.
  Local Notation cell:=(nat*nat)%type.
  Definition get {A:Type} (d:A) (m:table A) i:=
    match find m (N.of_nat i) with Some x=>x|None=>d end.
  Definition put {A:Type} (m:table A) i x:=save m (N.of_nat i) x.
  Lemma empty {A:Type} (d:A) i:get d blank i=d.
  Proof. unfold get. now rewrite missing. Qed.
  Lemma update {A:Type} (d:A) m i x j:
    get d (put m i x) j=if Nat.eqb j i then x else get d m j.
  Proof.
    unfold put,get. destruct (Nat.eqb_spec j i) as [->|H].
    - now rewrite changed.
    - rewrite other;[reflexivity|lia].
  Qed.
  Record memory:=Memory {rows:TreeHeap.heap; next:nat; cells:table cell}.
  Definition read h:=get (0,0) (cells h).
  Definition indexed m h:=rows m=h /\ next m=TreeHeap.top h /\
    forall i,read m i=TreeHeap.lookup h i.
  Definition start:=Memory [] 1 blank.
  Definition push m x:=Memory (x::rows m) (S (next m)) (put (cells m) (next m) x).
  Lemma initial:indexed start [].
  Proof. repeat split. intro i. apply empty. Qed.
  Lemma added m h p:indexed m h -> indexed (push m p) (p::h).
  Proof.
    intros [A [B C]]. unfold indexed. cbn [push rows next cells]. rewrite A,B.
    split;[reflexivity|]. split;[reflexivity|]. intro j.
    unfold read in *. cbn [push cells TreeHeap.lookup]. rewrite update,B,C. reflexivity.
  Qed.
  Definition load h:=fold_left push (rev_append h []) start.
  Theorem loaded h:indexed (load h) h.
  Proof.
    induction h as [|p h IH];[exact initial|].
    unfold load in *. cbn [rev_append]. rewrite rev_append_rev in IH |- *.
    rewrite app_nil_r in IH. rewrite fold_left_app. apply added,IH.
  Qed.
  Record move:=Move {destination:memory; numbers:table nat}.
  Definition address f:=get 0 (numbers f).
  Definition zero:=Move start blank.
  Definition valid f p:=indexed (destination f) (TreeHeap.target p) /\
    forall i,address f i=TreeHeap.index p i.
  Definition forward f (p:nat*nat*nat):=
    let '(i,l,r):=p in let a:=address f in
    Move (push (destination f) (a l,a r))
         (put (numbers f) i (next (destination f))).
  Lemma moved f p i l r:valid f p ->
    valid (forward f (i,l,r)) (TreeHeap.push p i l r).
  Proof.
    intros [A B]. split.
    - cbn [forward destination TreeHeap.push TreeHeap.target]. rewrite !B. apply added,A.
    - intro j. unfold address in *. cbn [forward numbers TreeHeap.push TreeHeap.index].
      rewrite update,(proj1 (proj2 A)),B. reflexivity.
  Qed.
  Definition flags:=table bool.
  Definition live m:=get false m.
  Fixpoint mark h i (m:flags) (keep:list (nat*nat*nat)):=match h with
    | []=>keep
    | (l,r)::xs=>if live m i then
        mark xs (Nat.pred i) (put (put m r true) l true) ((i,l,r)::keep)
      else mark xs (Nat.pred i) m keep end.
  Definition compress h i m pending:=fold_left forward (mark h i m pending) zero.
  Lemma traverse h m u:(forall j, live m j=u j) -> forall tail,
    exists f,valid f (TreeHeap.pack h u) /\
      compress h (length h) m tail=fold_left forward tail f.
  Proof.
    revert m u. induction h as [|[l r] h IH];intros m u A tail.
    - exists zero. split;[|reflexivity]. split;[exact initial|]. intro i. apply empty.
    - cbn [length TreeHeap.pack]. unfold compress. cbn [mark Nat.pred].
      change (S (length h)) with (TreeHeap.top h). rewrite A. destruct (u (TreeHeap.top h)).
      + assert (E:forall j,live (put (put m r true) l true) j=TreeHeap.include u l r j).
        { intro j. unfold live,TreeHeap.include in *. rewrite !update,A.
          now destruct (j=?l),(j=?r). }
        destruct (IH _ _ E ((TreeHeap.top h,l,r)::tail)) as [f [V C]].
        exists (forward f (TreeHeap.top h,l,r)). split;[apply moved,V|exact C].
      + apply IH,A.
  Qed.
  Definition visit (m:flags) (i:nat):=put m i true.
  Lemma visited roots:forall m j,live (fold_left visit roots m) j=
    TreeHeap.roots roots j || live m j.
  Proof.
    induction roots as [|i roots IH];intros m j;[reflexivity|].
    cbn [fold_left]. rewrite IH. unfold visit,live,TreeHeap.roots in *.
    rewrite update. cbn [existsb]. now destruct (j=?i),(existsb (Nat.eqb j) roots).
  Qed.
  Definition collect m roots:=
    compress (rows m) (Nat.pred (next m)) (fold_left visit roots blank) [].
  Theorem collection m h roots:indexed m h ->
    valid (collect m roots) (TreeHeap.compact h roots).
  Proof.
    intros [A [B _]]. unfold collect,TreeHeap.compact. rewrite A,B.
    assert (E:forall j,live (fold_left visit roots blank) j=TreeHeap.roots roots j).
    { intro j. rewrite visited. unfold live. now rewrite empty,orb_false_r. }
    destruct (traverse h _ _ E []) as [f [V C]].
    change (valid (compress h (length h) (fold_left visit roots blank) [])
      (TreeHeap.pack h (TreeHeap.roots roots))).
    now rewrite C.
  Qed.
End TreeCache.
