(* SPDX-License-Identifier: Apache-2.0 *)
(* Compute the transistor network at a powered master index.  The same
   geometry, including pin shapes, is used in the top-level assembly. *)
From Sable Require Export LibraryIndex.
From Sable Require Import LeafData.
From Coq Require Import List Bool Uint63.
Import ListNotations.
Module PlacedLibrary.
  Import LibraryIndex LeafSummary.
  Local Open Scope uint63_scope.
  Definition model:=(Format.master*realization)%type.
  Definition project (o:option model):=match o with
    | Some (m,v)=>abstract m v | None=>alias end.
  Definition validated (o:option model):=match o with
    | Some (m,v)=>realizes m v /\ exists data,
        derive CellLibrary.file CellLibrary.masters DeviceInstance.defs m data=Some v
    | None=>False end.
  Definition lookup (p:Format.master*Format.words):=
    let '(m,data):=p in
    option_map (pair m) (derive CellLibrary.file CellLibrary.masters DeviceInstance.defs m data).
  Definition full ms ds:=map lookup (combine ms ds).
  Definition table:=full DeviceInstance.selected LeafData.hints.
  Definition array:=Format.array_of None (None::table).
  Definition at_index i:=PArray.get array i.
  Local Opaque CellLibrary.file CellLibrary.masters DeviceInstance.defs
    DeviceInstance.selected LeafData.hints CellLibrary.table.
  Lemma unpack ms ds:
    library CellLibrary.file CellLibrary.masters DeviceInstance.defs ms ds=true ->
    views CellLibrary.file CellLibrary.masters DeviceInstance.defs ms ds=Some (map project (full ms ds)) /\
    Forall validated (full ms ds).
  Proof.
    revert ds. induction ms as [|m ms IH];intros [|d ds] H;
      [split;constructor|discriminate H|discriminate H|].
    cbn [library] in H. apply andb_true_iff in H as [A T].
    destruct (sound _ _ _ _ _ A) as [v [D R]].
    destruct (IH _ T) as [V K]. unfold views in *. unfold full in *.
    cbn [map combine lookup]. unfold prepared in V |- *. rewrite D. cbn [option_map Spice.collect]. rewrite V.
    split;[reflexivity|]. constructor;[exact (conj R (ex_intro _ _ D))|exact K].
  Qed.
  Lemma inject {A:Set} (x y:A):Some x=Some y -> y=x.
  Proof. now injection 1. Qed.
  Lemma exact:map project table=CellLibrary.table /\ Forall validated table.
  Proof.
    destruct (unpack _ _ CellLibrary.checked) as [V T]. split;[|exact T].
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 CellLibrary.technology))))) as H.
    unfold CellLibrary.entries in H. rewrite H in V. exact (inject _ _ V).
  Qed.
  Lemma agrees i:project (at_index i)=view_at i.
  Proof.
    pose proof (proj2 (maps project None (None::table)) i) as E.
    cbn [map] in E. rewrite (proj1 exact) in E. exact E.
  Qed.
  Local Opaque table at_index view_at SkyCells.lib.
  Lemma available i:Format.cellname (PArray.get SkyCells.lib i)<>[] ->
    exists v,
      at_index i=Some (PArray.get SkyCells.lib i,v) /\
      validated (at_index i) /\ view_at i=abstract (PArray.get SkyCells.lib i) v.
  Proof.
    intros N. pose proof (agrees i) as P. pose proof (name i) as A.
    rewrite <-P in A. rewrite <-A in N |- *. rewrite <-P.
    assert (H:at_index i=None \/ In (at_index i) table).
    { destruct (Hierarchy.array_entry None (None::table) i) as [E|[E|E]];
        [left;exact E|left;exact (eq_sym E)|right;exact E]. }
    assert (K:at_index i<>None).
    { intro E. rewrite E in N. exact (N eq_refl). }
    assert (R:validated (at_index i)).
    { destruct H as [H|H];[contradiction|exact (proj1 (Forall_forall _ _) (proj2 exact) _ H)]. }
    destruct (at_index i) as [[m v]|];[|contradiction].
    exists v. exact (conj eq_refl (conj R eq_refl)).
  Qed.
End PlacedLibrary.
