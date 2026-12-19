(* SPDX-License-Identifier: Apache-2.0 *)
(* A master and its mask-derived view are selected by the same tag.
   Prove this for every lookup, including the array defaults. *)
From Sable Require Export CellLibrary Hierarchy.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module LibraryIndex.
  Import LeafSummary.
  Local Open Scope uint63_scope.
  Section Tables.
    Context {A B:Set} (f:A->B).
    Definition coupled (a:PArray.array A) (b:PArray.array B):=
      PArray.length a=PArray.length b /\ forall i,f (PArray.get a i)=PArray.get b i.
    Lemma push a b i x:coupled a b ->
      coupled (PArray.set a i x) (PArray.set b i (f x)).
    Proof.
      intros [L E]. unfold coupled. rewrite !PArray.length_set. split;[exact L|].
      intro j. destruct (Uint63.eq_dec i j) as [<-|D].
      - destruct (i <? PArray.length a) eqn:K.
        + rewrite !PArray.get_set_same by (try rewrite <-L;assumption). reflexivity.
        + specialize (E i). rewrite !PArray.get_out_of_bounds in E by (try rewrite <-L;assumption).
          rewrite !PArray.get_out_of_bounds by (rewrite PArray.length_set;try rewrite <-L;assumption).
          now rewrite !PArray.default_set.
      - rewrite !PArray.get_set_other by exact D. apply E.
    Qed.
    Lemma maps (x:A) xs:coupled (Format.array_of x xs) (Format.array_of (f x) (map f xs)).
    Proof.
      unfold Format.array_of. rewrite map_length.
      assert (H:forall (ys:list A) (i:int) a b,coupled a b ->
        coupled
          (snd (fold_left (fun '(j,t) v=>(j+1,PArray.set t j v)) ys (i,a)))
          (snd (fold_left (fun '(j,t) v=>(j+1,PArray.set t j v)) (map f ys) (i,b)))).
      { induction ys as [|v ys IH];intros i a b C;[exact C|].
        cbn [fold_left map]. apply IH. now apply push. }
      apply H. unfold coupled. rewrite !PArray.length_make. split;[reflexivity|].
      intro i. now rewrite !PArray.get_make.
    Qed.
  End Tables.
  Definition view_at i:=PArray.get CellLibrary.index i.
  Definition reads:=represents CellLibrary.file CellLibrary.masters DeviceInstance.defs.
  Local Opaque CellLibrary.table CellLibrary.file CellLibrary.masters DeviceInstance.defs.
  Theorem entries:Forall2 reads DeviceInstance.selected CellLibrary.table.
  Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 CellLibrary.technology))))). Qed.
  Lemma projects a b:Forall2 reads a b -> map usage b=a.
  Proof.
    induction 1 as [|m v ms vs [d [l [_ [_ ->]]]] _ IH];[reflexivity|].
    cbn [map]. now rewrite IH.
  Qed.
  Theorem name i:usage (view_at i)=PArray.get SkyCells.lib i.
  Proof.
    pose proof (proj2 (maps usage alias (alias::CellLibrary.table)) i) as E.
    cbn [map] in E. rewrite (projects _ _ entries) in E. exact E.
  Qed.
  Definition evidence v:=exists data leaf,
    derive CellLibrary.file CellLibrary.masters DeviceInstance.defs (usage v) data=Some leaf /\
    realizes (usage v) leaf /\ v=abstract (usage v) leaf.
  Theorem realized i:Format.cellname (PArray.get SkyCells.lib i)<>[] -> evidence (view_at i).
  Proof.
    rewrite <-name. intro K.
    assert (M:In (view_at i) CellLibrary.table).
    { destruct (Hierarchy.array_entry alias (alias::CellLibrary.table) i) as [E|[E|I]].
      - change (view_at i=alias) in E. rewrite E in K. contradiction (K eq_refl).
      - change (alias=view_at i) in E. rewrite <-E in K. contradiction (K eq_refl).
      - exact I. }
    destruct (Hierarchy.witness _ _ _ entries _ M) as [m [_ [d [l [D [R A]]]]]].
    unfold evidence. rewrite A. exists d,l. exact (conj D (conj R eq_refl)).
  Qed.
End LibraryIndex.
