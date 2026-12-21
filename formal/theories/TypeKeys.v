(* SPDX-License-Identifier: Apache-2.0 *)
(* Assign dense signature IDs in order of first occurrence.
   A type index is not a signature ID. *)
From WAFER Require Export Initial Binary.
From Wasm Require Import datatypes_properties.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module TypeKeys.
  Local Open Scope N_scope.
  Module D:=Declarations.
  Definition dec:=function_type_eq_dec.
  Definition dictionary xs:=rev (nodup dec (rev xs)).
  Fixpoint position {A} (eqd:forall x y:A,{x=y}+{x<>y}) (xs:list A) y :=
    match xs with []=>O|x::ys=>if eqd x y then O else S (position eqd ys y) end.
  Definition rank {A} (eqd:forall x y:A,{x=y}+{x<>y}) (xs:list A) y :=
    N.of_nat (position eqd xs y).
  Definition tag xs:=rank dec (dictionary xs).
  Lemma hit {A} eqd (xs:list A) y : In y xs ->
    nth_error xs (N.to_nat (rank eqd xs y))=Some y.
  Proof.
    unfold rank. rewrite Nat2N.id. induction xs as [|x xs IH];[intros []|].
    intro I. cbn [position]. destruct (eqd x y); [now subst|].
    apply IH. destruct I; [contradiction|assumption].
  Qed.
  Lemma range {A} eqd (xs:list A) y : In y xs -> rank eqd xs y<D.len xs.
  Proof.
    intro I. pose proof (hit eqd xs y I) as E.
    assert (X:(N.to_nat (rank eqd xs y)<length xs)%nat) by (apply nth_error_Some;congruence).
    unfold D.len. lia.
  Qed.
  Lemma unique xs : NoDup (dictionary xs).
  Proof. apply NoDup_rev,NoDup_nodup. Qed.
  Lemma present xs t : In t (dictionary xs) <-> In t xs.
  Proof. unfold dictionary. rewrite <-in_rev,nodup_In,<-in_rev;reflexivity. Qed.
  Lemma size xs : D.len (dictionary xs)<=D.len xs.
  Proof.
    assert (L:incl (dictionary xs) xs) by (intros t H;now apply present).
    pose proof (NoDup_incl_length (unique xs) L). unfold D.len. lia.
  Qed.
  Lemma append xs t : dictionary (xs++[t])=
     if in_dec dec t xs then dictionary xs else dictionary xs++[t].
  Proof.
    unfold dictionary. rewrite rev_app_distr. cbn [rev app nodup].
    destruct (in_dec dec t (rev xs)),(in_dec dec t xs);try reflexivity;
      exfalso;apply n;[apply (proj2 (in_rev xs t))|apply (proj1 (in_rev xs t))];assumption.
  Qed.
  Lemma found xs y : D.len xs < 2^32 -> In y xs ->
    Signatures.key (dictionary xs) (tag xs y) y.
  Proof.
    intros L I. apply (proj2 (present _ _)) in I.
    split;[|apply hit;assumption]. unfold tag.
    pose proof (size xs). pose proof (range dec _ _ I);lia.
  Qed.
  Theorem agree xs t u : D.len xs < 2^32 -> In t xs -> In u xs ->
    (tag xs t=tag xs u <-> t=u).
  Proof.
    intros H X Y. exact (Signatures.agree _ _ _ _ _ (unique xs) (found xs t H X) (found xs u H Y)).
  Qed.
  Lemma keep {A} eqd (xs:list A) ys t : In t xs ->
    rank eqd (xs++ys) t=rank eqd xs t.
  Proof.
    unfold rank. induction xs as [|x xs IH];[intros []|].
    cbn [position app]. destruct (eqd _ _);[reflexivity|].
    intros [E|I];[contradiction|]. specialize (IH I). lia.
  Qed.
  Lemma miss {A} eqd (xs:list A) t : ~In t xs -> rank eqd xs t=D.len xs.
  Proof.
    unfold rank,D.len. induction xs as [|x xs IH];[reflexivity|].
    intros I. cbn [position length]. destruct (eqd x t) as [E|E];[exfalso;apply I;now left|].
    specialize (IH ltac:(intro H;apply I;now right)). lia.
  Qed.
  Lemma new {A} eqd (xs:list A) t : ~In t xs -> rank eqd (xs++[t]) t=D.len xs.
  Proof.
    unfold rank,D.len. induction xs as [|x xs IH].
    - cbn [position app]. destruct (eqd t t);[reflexivity|contradiction].
    - intros I. cbn [position app length]. destruct (eqd x t) as [E|E];[exfalso;apply I;now left|].
      specialize (IH ltac:(intro H;apply I;now right)). lia.
  Qed.
  Theorem stable xs ys t : In t xs -> tag (xs++ys) t=tag xs t.
  Proof.
    intros I. induction ys using rev_ind;[now rewrite app_nil_r|].
    rewrite app_assoc. unfold tag at 1. rewrite append.
    destruct (in_dec _ _ _);[exact IHys|]. rewrite keep;[exact IHys|].
    apply present,in_or_app. now left.
  Qed.
  Theorem next xs t : ~In t xs -> tag (xs++[t]) t=D.len (dictionary xs).
  Proof.
    intro I. unfold tag. rewrite append. destruct (in_dec _ _ _); [contradiction|].
    apply new. intro K;apply I. now apply present.
  Qed.
End TypeKeys.
