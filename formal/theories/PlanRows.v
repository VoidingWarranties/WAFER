(* SPDX-License-Identifier: Apache-2.0 *)
(* The exact order and identity of the powered assignments.  A rising
   cell's state key and D wire must be the ones used by the register cut. *)
From WAFER Require Export SignalOrder PowerModel Sequential Exact.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module PlanRows.
  Local Open Scope uint63_scope.
  Import PowerModel Format SignalOrder.
  Definition listing lib w:=Cut.as_list (PArray.get (rows lib w)) (schedule w).
  Definition plan:=listing SkyCells.lib description.
  Definition table:=rows SkyCells.lib description.
  Definition entries:=Exact.range (count description) (PArray.get table).
  Definition master_of r:=PArray.get SkyCells.lib (tag r).
  Lemma scheduled lib w:map item (listing lib w)=sequence lib w.
  Proof.
    assert (H:forall (a:PArray.array int) (t:PArray.array row) k n rs,
      map item (Cut.unpack (PArray.get t) a k n rs)=
        Cut.unpack (fun i=>item (PArray.get t i)) a k n (map item rs)).
    { intros a t k. induction k as [|k IH];intros n rs;[reflexivity|].
      cbn [Cut.unpack]. apply IH. }
    unfold listing,sequence,Cut.as_list. now rewrite H.
  Qed.
  Definition same_effect (x y:effect):{x=y}+{x<>y}.
  Proof.
    decide equality. unfold dnf,product,term. apply list_eq_dec,list_eq_dec.
    decide equality;[apply Bool.bool_dec|apply PeanoNat.Nat.eq_dec].
  Defined.
  Definition matches m d:=
    if same_effect (function m) (behavior d)
    then Nat.eqb (length (inputs m)) (length (args d)) else false.
  Definition cut (ws:Format.words) d:=
    match behavior d with
    | Rising=>let i:=Lit.blit (slot d) in
        negb (i=?0) && negb (i=?1) && (i<=?624) && Lit.is_pos (slot d) &&
        (PArray.get ws (slot d)=?nth 1 (args d) 0) && Nat.eqb (length (args d)) 2
    | _=>true end.
  Definition tagged r:=
    if tag r=?0 then match behavior (item r),args (item r) with
      | Buffer,[_]=>true|_,_=>false end
    else match cellname (master_of r) with
      | []=>false | _=>matches (master_of r) (item r) end.
  Definition check:=
    let ws:=Powered.wiring circuit in
    SignalOrder.check circuit && forallb (fun r=>tagged r && cut ws (item r)) plan.
  Local Opaque circuit plan SkyCells.lib description Powered.wiring.
  Lemma running:map item plan=Powered.cells circuit.
  Proof. exact (scheduled SkyCells.lib description). Qed.
  Local Transparent circuit plan SkyCells.lib description Powered.wiring.
  Theorem verified:check=true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque circuit plan SkyCells.lib description Powered.wiring.
  Theorem ordered:SignalOrder.check circuit=true.
  Proof. exact (proj1 (proj1 (andb_true_iff _ _) verified)). Qed.
  Lemma meta r:In r plan -> tagged r=true /\ cut (Powered.wiring circuit) (item r)=true.
  Proof.
    intros I. apply andb_true_iff.
    exact (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _) verified)) r I).
  Qed.
  Lemma alias_shape d:
    (match behavior d,args d with Buffer,[_]=>true|_,_=>false end)=true ->
    behavior d=Buffer /\ exists i,args d=[i].
  Proof.
    destruct d as [e a o k]. cbn [args behavior]. destruct e;try solve [intros H;discriminate H].
    destruct a as [|i [|j a]];intros H;try discriminate H.
    split;[reflexivity|now exists i].
  Qed.
  Lemma alias r:In r plan -> (tag r=?0)=true ->
    behavior (item r)=Buffer /\ exists i,args (item r)=[i].
  Proof.
    intros M K. pose proof (proj1 (meta _ M)) as E. clear M. unfold tagged in E. rewrite K in E.
    exact (alias_shape _ E).
  Qed.
  Lemma matched m d:
    (match cellname m with []=>false|_=>matches m d end)=true ->
    cellname m<>[] /\ function m=behavior d /\ length (inputs m)=length (args d).
  Proof.
    destruct (cellname m);intros E;[discriminate E|]. split;[discriminate|].
    unfold matches in E. destruct (same_effect _ _) as [Y|];[|discriminate E].
    exact (conj Y (proj1 (PeanoNat.Nat.eqb_eq _ _) E)).
  Qed.
  Lemma cell r:In r plan -> (tag r=?0)=false ->
    cellname (master_of r)<>[] /\
    function (master_of r)=behavior (item r) /\
    length (inputs (master_of r))=length (args (item r)).
  Proof.
    intros M K. pose proof (proj1 (meta _ M)) as E. clear M. unfold tagged in E. rewrite K in E.
    exact (matched _ _ E).
  Qed.
  Definition stored (q:Valuation.t) (key:int):=q (Lit.blit key).
  Lemma state_spec c d:cut (Powered.wiring c) d=true -> behavior d=Rising ->
    (forall q p,Aig.value (Boundary.present q p) (slot d)=stored q (slot d)) /\
    (forall q p,stored (Sequential.tick c q p) (slot d)=
       Sequential.values c q p (nth 1 (args d) 0)) /\
    In (nth 1 (args d) 0) (args d).
  Proof.
    intros E B. unfold cut in E. rewrite B in E.
    rewrite !andb_true_iff,!negb_true_iff,Uint63.eqb_spec,PeanoNat.Nat.eqb_eq in E.
    destruct E as [[[[[Z U] L] P] J] A]. split.
    - intros q p. unfold Aig.value,Lit.interp,Var.interp,Boundary.present,Boundary.frame.
      now rewrite P,Z,U,L.
    - split.
      + intros q p. unfold stored,Sequential.tick. now rewrite Lit.lit_blit,J by exact P.
      + remember (args d) as a. destruct a as [|i [|j l]];try discriminate A. now right;left.
  Qed.
  Lemma state r:In r plan -> behavior (item r)=Rising ->
    let d:=item r in
    (forall q p,Aig.value (Boundary.present q p) (slot d)=stored q (slot d)) /\
    (forall q p,stored (Sequential.tick circuit q p) (slot d)=
       Sequential.values circuit q p (nth 1 (args d) 0)) /\
    In (nth 1 (args d) 0) (args d).
  Proof.
    intros M B. exact (state_spec _ _ (proj2 (meta _ M)) B).
  Qed.
End PlanRows.
