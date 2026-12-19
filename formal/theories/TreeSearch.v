(* SPDX-License-Identifier: Apache-2.0 *)
(* Programs see data constructors, never proof objects. Compute tests
   on encodings and prove them equal to decidable choices. *)
From Sable Require Export Sapling.
From Coq Require Import List Bool NArith.
Import ListNotations.
Module TreeSearch.
  Import Sapling.
  Fixpoint same x y {struct x}:bool:=match x,y with
    | T,T=>true
    | P u v,P w z=>if same u w then same v z else false
    | _,_=>false end.
  Lemma equal x y:same x y=true <-> x=y.
  Proof.
    revert y. induction x as [|u U v V];intros [|w z];cbn [same];try (split;congruence).
    destruct (same u w) eqn:E.
    - apply U in E. subst w. rewrite V. split;congruence.
    - split;[discriminate|intro A]. injection A as A _. apply U in A. congruence.
  Qed.
  Definition faithful {A} (e:A->tree):=forall x y,e x=e y -> x=y.
  Definition test {A} (p:A->A->bool):=forall x y,p x y=true <-> x=y.
  Definition chosen {P Q:Prop} (b:{P}+{Q}):=if b then true else false.
  Section Search.
    Context {A:Type} (b:A->A->bool).
    Fixpoint member x ys:=match ys with
      | []=>false|y::ys=>if b x y then true else member x ys end.
    Fixpoint distinct xs:=match xs with
      | []=>[]|x::xs=>if member x xs then distinct xs else x::distinct xs end.
    Fixpoint place xs y:=match xs with
      | []=>O | x::xs=>if b x y then O else S (place xs y) end.
    Definition index xs y:=N.of_nat (place xs y).
    Hypothesis B:test b.
    Variable dec:forall x y:A,{x=y}+{x<>y}.
    Lemma found x ys:member x ys=true <-> In x ys.
    Proof.
      induction ys as [|y ys IH];cbn [member In];[split;[discriminate|tauto]|].
      destruct (b x y) eqn:E.
      - apply B in E. subst;intuition.
      - rewrite IH. split;[tauto|]. intros [->|H];[|assumption].
        pose proof (proj2 (B x x) eq_refl). congruence.
    Qed.
    Lemma membership x ys:member x ys=chosen (in_dec dec x ys).
    Proof.
      unfold chosen. destruct (in_dec _ _ _);[now apply found|].
      destruct (member _ _) eqn:E;[now apply found in E|reflexivity].
    Qed.
    Lemma without_duplicates xs:distinct xs=nodup dec xs.
    Proof.
      induction xs as [|x xs IH];[reflexivity|].
      cbn [distinct nodup]. rewrite membership,IH. now destruct (in_dec dec x xs).
    Qed.
  End Search.
  Definition functions:=(same,@distinct tree,@index tree).
End TreeSearch.
