(* SPDX-License-Identifier: Apache-2.0 *)
(* A segment is a bounded replacement. These relations track address
   identity across a whole list of possibly overlapping writes. *)
From Sable Require Export Rows Install.
From Wasm Require Import datatypes operations.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module PatchList.
  Local Open Scope nat_scope.
  Definition put {A} (xs:list A) at0 ys :=
    firstn at0 xs ++ ys ++ skipn (at0 + length ys) xs.
  Lemma length_ok {A} (xs:list A) at0 ys : at0+length ys<=length xs ->
    length (put xs at0 ys)=length xs.
  Proof.
    intro H. unfold put. rewrite !app_length,firstn_length,skipn_length. lia.
  Qed.
  Lemma before {A} (xs:list A) n j : j<n ->
    nth_error (firstn n xs) j=nth_error xs j.
  Proof.
    revert xs j. induction n as [|n IH];intros xs j L;[lia|].
    destruct xs as [|x xs],j;try reflexivity. cbn [firstn nth_error]. apply IH;lia.
  Qed.
  Lemma after {A} (xs:list A) n j :
    nth_error (skipn n xs) j=nth_error xs (n+j).
  Proof.
    revert xs. induction n;intros [|x xs];try reflexivity. destruct j;reflexivity. apply IHn.
  Qed.
  Theorem writes {A} (xs:list A) at0 ys j :
    at0+length ys<=length xs ->
    nth_error (put xs at0 ys) j=
    if (at0<=?j)&&(j<?at0+length ys) then nth_error ys (j-at0) else nth_error xs j.
  Proof.
    intro H. unfold put. destruct (Nat.leb_spec0 at0 j) as [E|E].
    - rewrite nth_error_app2,firstn_length,Nat.min_l by (rewrite ?firstn_length;lia).
      cbn [andb]. destruct (Nat.ltb_spec0 j (at0+length ys)).
      + rewrite nth_error_app1 by lia. reflexivity.
      + rewrite nth_error_app2,after by lia. f_equal. lia.
    - rewrite nth_error_app1 by (rewrite firstn_length;lia).
      rewrite before by lia. reflexivity.
  Qed.
  Lemma all {A} (P:A->Prop) xs j ys :
    Forall P xs -> Forall P ys -> Forall P (put xs j ys).
  Proof.
    intros X Y. unfold put. rewrite !Forall_app.
    pose proof X as Z. rewrite <-(firstn_skipn j xs),Forall_app in X.
    rewrite <-(firstn_skipn (j+length ys) xs),Forall_app in Z. tauto.
  Qed.
  Definition follow {A} (R:A->A->Prop) xs ys :=
    forall i x,nth_error xs i=Some x -> exists y,nth_error ys i=Some y /\ R x y.
  Lemma same {A} (R:A->A->Prop) (xs:list A) : (forall x,R x x) -> follow R xs xs.
  Proof. intros H i x E. exists x;auto. Qed.
  Lemma change {A} (R:A->A->Prop) xs k a b :
    (forall x,R x x) -> nth_error xs k=Some a -> R a b ->
    follow R xs (seq.set_nth b xs k b).
  Proof.
    intros U H L i x E. rewrite (proj2 (Variables.lookup_set _ _ b (Variables.present _ _ _ H))).
    destruct (Nat.eqb_spec i k);[subst i;exists b;split;congruence|eauto].
  Qed.
  Lemma move {A B} (P:A->B->Prop) (R:A->A->Prop) xs ys js ts :
    (forall x y t,R x y -> P x t -> P y t) ->
    follow R xs ys -> Forall2 (Catalog.entry xs P) js ts -> Forall2 (Catalog.entry ys P) js ts.
  Proof.
    intros H U V. eapply Forall2_impl;[|exact V].
    intros i t [x [I J]]. destruct (U i x I) as [y [K L]]. exists y;eauto.
  Qed.
  Lemma chain {A} (R:A->A->Prop) xs ys zs :
    (forall x y z,R x y -> R y z -> R x z) ->
    follow R xs ys -> follow R ys zs -> follow R xs zs.
  Proof.
    intros H P Q i x E. destruct (P _ _ E) as [y [F U]].
    destruct (Q _ _ F) as [z [G V]]. exists z;eauto.
  Qed.
  Lemma fold {A B C} (f:A->B->C) {S:Type} (g:S->C->S) (R:S->S->Prop) (fits:S->A->B->Prop) s xs ys :
    (forall v,R v v) -> (forall u v w,R u v -> R v w -> R u w) ->
    (forall u v a b,R u v -> fits u a b -> R v (g v (f a b))) ->
    Forall2 (fits s) xs ys ->
    R s (fold_left g (map (fun p=>f (fst p) (snd p)) (combine xs ys)) s).
  Proof.
    intros H T K Q.
    assert (L:forall v,R s v ->
      R s (fold_left g (map (fun p=>f (fst p) (snd p)) (combine xs ys)) v)).
    { induction Q as [|a b xs ys F Q IH]; intros v U; [exact U|].
      cbn [combine map fst snd fold_left]. apply IH. eauto. }
    now apply L.
  Qed.
  Lemma zip {A B C} (f:A->B) xs (ys:list C) :
    combine (map f xs) ys=map (fun p=>(f (fst p),snd p)) (combine xs ys).
  Proof. revert ys;induction xs;intros [|y ys];try reflexivity;cbn;now rewrite IHxs. Qed.
End PatchList.
