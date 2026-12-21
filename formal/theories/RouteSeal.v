(* SPDX-License-Identifier: Apache-2.0 *)
(* Relate both traversals of the byte-checked powered netlist to the
   directory used to admit placements, and bind all the alias wires. *)
From WAFER Require Export RouteIndex LibraryIndex.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations CellLogic.
Module RouteSeal.
  Import RouteIndex PlanRows PowerModel Format.
  Local Open Scope uint63_scope.
  Definition eq_int (x y:int):{x=y}+{x<>y}.
  Proof.
    destruct (x=?y) eqn:E;[left;now apply Uint63.eqb_spec|].
    right. intro D. apply Uint63.eqb_spec in D. now rewrite D in E.
  Defined.
  Definition eq_row (x y:row):{x=y}+{x<>y}.
  Proof.
    decide equality;try apply eq_int. decide equality;
      [apply eq_int|apply eq_int|apply list_eq_dec,eq_int|apply same_effect].
  Defined.
  Definition found (xs:PArray.array row) r:=
    (name r <? PArray.length xs) &&
    (if eq_row (PArray.get xs (name r)) r then true else false).
  Definition normal (ps:words) i:=if i <? first then PArray.get ps i else i.
  Definition source r:=hd 0 (args (item r)).
  Definition target r:=dest (item r).
  Definition explains ps i r:=
    (tag r=?0) && (target r=?i) && (source r=?normal ps i).
  Definition resolved ps rs i:=(normal ps i <? 120000) &&
    ((i=?normal ps i) || existsb (explains ps i) rs).
  Definition joined xs ps r:=
    if tag r=?0 then normal ps (target r)=?normal ps (source r)
    else found xs r.
  Definition actual:=capacity description.
  Definition check:=
    let forward:=selected actual entries in
    let backward:=selected actual plan in
    let ps:=mapped entries in
    (PArray.length forward=?actual) &&
    forallb (joined forward ps) plan &&
    forallb (fun r=>(tag r=?0) || found backward r) entries &&
    forallb (resolved ps plan) (Sites.range 0 first).
  Theorem verified:check=true.
  Proof. vm_compute. reflexivity. Qed.
  Definition directory t:=
    NetNames.size t=actual /\ NetNames.catalog t=CellLibrary.index /\
    NetNames.cells t=selected actual entries /\ NetNames.alias t=mapped entries.
  Theorem projected ls t:NetNames.build SkyCells.lib description ls CellLibrary.table=Some t ->
    directory t.
  Proof.
    intro D. unfold directory,actual,entries,PlanRows.table,CellLibrary.index.
    exact (projections SkyCells.lib description ls CellLibrary.table t D).
  Qed.
  Local Opaque entries plan actual selected mapped CellLibrary.table.
  Lemma look xs r:found xs r=true ->
    (name r <? PArray.length xs)=true /\ PArray.get xs (name r)=r.
  Proof.
    unfold found. rewrite andb_true_iff. intros [N K]. split;[exact N|].
    destruct (eq_row _ _) as [D|];[exact D|discriminate K].
  Qed.
  Lemma bound:(PArray.length (selected actual entries)=?actual)=true.
  Proof. exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _)
    (proj1 (proj1 (andb_true_iff _ _) verified)))))). Qed.
  Lemma scheduled_row r:In r plan ->
    joined (selected actual entries) (mapped entries) r=true.
  Proof.
    intro I. pose proof (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _)
      (proj1 (proj1 (andb_true_iff _ _) verified))))) as K.
    exact (proj1 (forallb_forall _ _) (proj2 K) r I).
  Qed.
  Theorem placed t r:directory t -> In r plan -> (tag r=?0)=false ->
    In (name r) (Sites.range 0 (NetNames.size t)) /\
    PArray.get (NetNames.cells t) (name r)=r.
  Proof.
    intros [S [_ [C _]]] I K. pose proof (scheduled_row _ I) as H.
    unfold joined in H. rewrite K in H. destruct (look _ _ H) as [L E].
    rewrite S,C. split;[|exact E]. apply RouteIndex.range.
    rewrite (proj1 (Uint63.eqb_spec _ _) bound) in L. exact L.
  Qed.
  Lemma returns r:In r entries -> (tag r=?0)=false -> In r plan.
  Proof.
    intros I K. pose proof (proj2 (proj1 (andb_true_iff _ _)
      (proj1 (proj1 (andb_true_iff _ _) verified)))) as H.
    pose proof (proj1 (forallb_forall _ _) H r I) as L. cbv beta in L.
    rewrite K in L. cbn [orb] in L.
    pose proof (member actual plan (name r)) as P. cbv zeta in P.
    rewrite (proj2 (look _ _ L)) in P. exact (P K).
  Qed.
  Theorem accounted t i:directory t ->
    let r:=PArray.get (NetNames.cells t) i in (tag r=?0)=false -> In r plan.
  Proof.
    intros [_ [_ [C _]]]. cbv zeta. rewrite C. intro K.
    exact (returns _ (member _ _ _ K) K).
  Qed.
  Lemma alias t r:directory t -> In r plan -> (tag r=?0)=true ->
    NetNames.wire t (target r)=NetNames.wire t (source r).
  Proof.
    intros [_ [_ [_ A]]] I K. pose proof (scheduled_row _ I) as H.
    unfold joined in H. rewrite K in H. apply Uint63.eqb_spec in H.
    unfold NetNames.wire. rewrite A. exact (f_equal (Uint63.add 1) H).
  Qed.
  Lemma complete t i:directory t -> (i <? first)=true ->
    resolved (NetNames.alias t) plan i=true.
  Proof.
    intros [_ [_ [_ A]]] L. rewrite A.
    exact (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _) verified))
      i (RouteIndex.range i first L)).
  Qed.
  Lemma resolution t i:directory t -> (i <? first)=true ->
    let j:=normal (NetNames.alias t) i in
    (j <? 120000)=true /\ (i=j \/ exists r, In r plan /\ (tag r=?0)=true /\
      target r=i /\ source r=j).
  Proof.
    intros D L. pose proof (complete _ _ D L) as H.
    unfold resolved in H. apply andb_true_iff in H as [B H]. split;[exact B|].
    apply orb_true_iff in H as [K|K].
    - left. now apply Uint63.eqb_spec.
    - right. apply existsb_exists in K as [r [I K]]. exists r. split;[exact I|].
      unfold explains in K. apply andb_true_iff in K as [K B1].
      apply andb_true_iff in K as [A B2].
      exact (conj A (conj (proj1 (Uint63.eqb_spec _ _) B2) (proj1 (Uint63.eqb_spec _ _) B1))).
  Qed.
End RouteSeal.
