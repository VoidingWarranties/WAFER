(* SPDX-License-Identifier: Apache-2.0 *)
(* An accepted instance always refers to a real, scheduled row. Its
   library master actually occurs in the stream, under exactly its name. *)
From Sable Require Export RouteSeal.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations.
Module InstanceName.
  Local Open Scope uint63_scope.
  Import Format LeafSummary.
  Lemma spelled a b:equal a b=true -> a=b.
  Proof.
    revert b. induction a as [|i a IH];intros [|j b] D;try discriminate;[reflexivity|].
    cbn [equal] in D. apply andb_true_iff in D as [I J]. apply Uint63.eqb_spec in I.
    now rewrite I,(IH _ J).
  Qed.
  Definition marked ls v:=(v,NetNames.present ls v).
  Definition catalog vs:=array_of alias (alias::vs).
  Definition used ls vs:=array_of false (false::map (NetNames.present ls) vs).
  Local Opaque NetNames.present.
  Lemma agree ls vs i:PArray.get (used ls vs) i=true ->
    NetNames.present ls (PArray.get (catalog vs) i)=true.
  Proof.
    set (xs:=(alias,false)::map (marked ls) vs).
    set (k:=PArray.get (array_of (alias,false) xs) i).
    assert (A:fst k=PArray.get (catalog vs) i).
    { pose proof (proj2 (LibraryIndex.maps fst (alias,false) xs) i) as H.
      unfold xs in H. cbn [map fst] in H. rewrite map_map in H.
      change (fst k=PArray.get (array_of alias (alias::map (fun v=>v) vs)) i) in H.
      now rewrite map_id in H. }
    assert (B:snd k=PArray.get (used ls vs) i).
    { pose proof (proj2 (LibraryIndex.maps snd (alias,false) xs) i) as H.
      unfold xs in H. cbn [map snd] in H. rewrite map_map in H. exact H. }
    rewrite <-A,<-B. intro H.
    assert (K:k=(alias,false) \/ In k (map (marked ls) vs)).
    { destruct (Hierarchy.array_entry (alias,false) xs i) as [E|[E|E]];
       [left;exact E|left;exact (eq_sym E)|right;exact E]. }
    destruct K as [E|M];[rewrite E in H;discriminate H|].
    apply in_map_iff in M as [v [E _]]. rewrite <-E in H |- *. exact H.
  Qed.
  Local Opaque NetNames.record_row NetNames.visible rows capacity count names tabulate Exact.range.
  Lemma allowed lib w ls vs t:NetNames.build lib w ls vs=Some t ->
    forall i,PArray.get (NetNames.allowed t) i=true ->
    NetNames.present ls (PArray.get (NetNames.catalog t) i)=true.
  Proof.
    unfold NetNames.build. destruct (_ && _ && _ && _);[|discriminate].
    injection 1 as <-. intro i. exact (agree ls vs i).
  Qed.
  Definition request t m k r v:=
    PArray.get (NetNames.cells t) (name r)=r /\
    v=PArray.get (NetNames.catalog t) (tag r) /\ (tag r=?0)=false /\
    PArray.get (NetNames.allowed t) (tag r)=true /\ m=cellname (usage v) /\
    NetNames.lookup 20 (NetNames.labels t) k first (NetNames.size t)=Some (name r).
  Local Opaque NetNames.lookup.
  Lemma admitted t m k r v:NetNames.instance t m k=Some (r,v) -> request t m k r v.
  Proof.
    unfold NetNames.instance. destruct (NetNames.lookup _ _ _ _ _) as [i|] eqn:L;[|discriminate].
    destruct (_ && _ && _ && _ && _ && _) eqn:D;[|discriminate].
    injection 1 as <- <-. rewrite !andb_true_iff in D.
    destruct D as [[[[[_ _] B] N] U] E]. apply Uint63.eqb_spec in N.
    unfold request. rewrite N. split;[reflexivity|]. split;[reflexivity|].
    split;[|exact (conj U (conj (spelled _ _ E) L))].
    apply not_true_is_false. intro Y. apply Uint63.eqb_spec in Y. rewrite Y in B. discriminate B.
  Qed.
  Local Transparent NetNames.present.
  Lemma locate ls v:NetNames.present ls v=true ->
    exists c,In c ls /\ GdsStream.name c=cellname (usage v) /\
      GdsStream.at_name (cellname (usage v)) ls=Some c.
  Proof.
    unfold NetNames.present. destruct (GdsStream.at_name _ _) as [c|] eqn:L;[|discriminate].
    intros _. exists c. pose proof L as E. unfold GdsStream.at_name in E.
    apply find_some in E as [I N]. exact (conj I (conj (spelled _ _ N) eq_refl)).
  Qed.
  Lemma derived f cs defs m d v:derive f cs defs m d=Some v ->
    GdsStream.at_name (cellname m) cs=Some (span v) /\
    LeafGeometry.read f (span v)=Some (masks v).
  Proof.
    unfold derive. destruct (GdsStream.at_name _ _) as [a|];[|discriminate].
    destruct (Spice.by_name _ _) as [b|];[|discriminate].
    destruct (LeafGeometry.read _ _) as [u|] eqn:L;[|discriminate].
    destruct (Spice.decode _ _) as [c|];[|discriminate].
    destruct (DevicesFromMask.extract _ _);[|discriminate].
    injection 1 as <-. exact (conj eq_refl L).
  Qed.
  Import RouteSeal PlanRows PowerModel.
  Local Opaque plan description DeviceInstance.defs CellLibrary.table CellLibrary.masters
    CellLibrary.file CellLibrary.index SkyCells.lib.
  Definition loaded ls t:=NetNames.build SkyCells.lib description ls CellLibrary.table=Some t.
  Theorem registered ls t m k r v:loaded ls t -> NetNames.instance t m k=Some (r,v) ->
    PArray.get (NetNames.cells t) (name r)=r /\ In r plan /\ (tag r=?0)=false /\
    v=LibraryIndex.view_at (tag r) /\ m=cellname (master_of r) /\
    exists c,In c ls /\ GdsStream.name c=m /\ GdsStream.at_name m ls=Some c.
  Proof.
    intros H E. destruct (admitted _ _ _ _ _ E) as [A [V [N [Y [M _]]]]].
    pose proof (projected _ _ H) as D. split;[exact A|].
    split.
    - pose proof (accounted t (name r) D) as R. cbv zeta in R. rewrite A in R. exact (R N).
    - split;[exact N|].
      pose proof (allowed _ _ _ _ _ H _ Y) as P. rewrite <-V in P.
      rewrite (proj1 (proj2 D)) in V. change (v=LibraryIndex.view_at (tag r)) in V.
      split;[exact V|]. split.
      + rewrite M,V,LibraryIndex.name. reflexivity.
      + rewrite M. exact (locate _ _ P).
  Qed.
End InstanceName.
