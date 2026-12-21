(* SPDX-License-Identifier: Apache-2.0 *)
(* A local node index is the one used by Switch. A port is assigned
   its rail, its numbered argument wire, or the device's own driver. *)
From WAFER Require Export PortRules InstanceName WaveCircuit.
From Coq Require Import List Bool Lia ZArith Uint63.
Import ListNotations CellLogic.
Module PinMap.
  Import Format LeafSummary RouteSeal PlanRows PortRules.
  Local Open Scope uint63_scope.
  Local Opaque plan entries CellLibrary.table SkyCells.lib.
  Inductive port (d:device) (out:nat):nat->int->Prop:=
    | ground:port d out 0%nat 0
    | supply:port d out 1%nat 1
    | arg j:(j<length (args d))%nat -> port d out (2+j)%nat (nth j (args d) 0)
    | drive:behavior d<>Passive -> port d out out (dest d).
  Lemma primary t i:directory t -> (i <? 21)=true ->
    NetNames.wire t i=1+i.
  Proof.
    intros [_ [_ [_ A]]] L. unfold NetNames.wire. rewrite A.
    pose proof (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _) PortRules.verified))
      _ (RouteIndex.range i 21 L)) as X.
    exact (f_equal (Uint63.add 1) (proj1 (Uint63.eqb_spec _ _) X)).
  Qed.
  Lemma selected v:In v CellLibrary.table -> numbered v=true.
  Proof.
    intro I. exact (proj1 (forallb_forall _ _) (proj1 (proj1 (andb_true_iff _ _)
       (proj1 (proj1 (andb_true_iff _ _) PortRules.verified)))) v I).
  Qed.
  Lemma bounded r:In r plan -> within (item r)=true.
  Proof.
    intro I. exact (proj1 (forallb_forall _ _) (proj2 (proj1 (andb_true_iff _ _)
       (proj1 (proj1 (andb_true_iff _ _) PortRules.verified)))) r I).
  Qed.
  Lemma limit r out j i:In r plan -> port (item r) out j i -> (i <? 120000)=true.
  Proof.
    intro I. pose proof (bounded r I) as B. unfold within in B.
    apply andb_true_iff in B as [D W].
    intros P. destruct P as [| |j L|];[reflexivity|reflexivity| |exact D].
    exact (proj1 (forallb_forall _ _) W _ (nth_In _ _ L)).
  Qed.
  Lemma gt i j:(j <? i)=true -> (i<=?j)=false.
  Proof.
    intro L. apply not_true_is_false. intro E. apply Uint63.leb_spec in E.
    apply Uint63.ltb_spec in L. lia.
  Qed.
  Lemma connected t r v i j:
    (2 <? i)=true -> (i<=?2+Cut.code (length (args (item r))))=true ->
    Z.to_nat (to_Z (i-3))=j ->
    NetNames.connection t r v i=NetNames.wire t (nth j (args (item r)) 0).
  Proof.
    intros X Y Z. unfold NetNames.connection. rewrite (gt _ _ X),Y. now subst j.
  Qed.
  Lemma placed_arg n j:(j<n)%nat ->
    In (code (2+j)%nat) (map (fun i=>1+Cut.code i) (seq 0 (2+n))).
  Proof.
    intro L. unfold code. change (In ((fun i=>1+Cut.code i) (2+j)%nat)
      (map (fun i=>1+Cut.code i) (seq 0 (2+n)))).
    apply in_map,in_seq. lia.
  Qed.
  Lemma decoded t r v i j:
    arity v=length (args (item r)) ->
    (2 <? i) && (i<=?2+Cut.code (arity v)) && Nat.eqb (Z.to_nat (to_Z (i-3))) j=true ->
    NetNames.connection t r v i=NetNames.wire t (nth j (args (item r)) 0).
  Proof.
    intros A E. apply andb_true_iff in E as [E B].
    apply andb_true_iff in E as [X Y]. rewrite A in Y.
    exact (connected t r v _ _ X Y (proj1 (Nat.eqb_eq _ _) B)).
  Qed.
  Lemma argument t r v j:(j<6)%nat ->
    arity v=length (args (item r)) -> numbered v=true -> (j<arity v)%nat ->
    In (code (2+j)%nat) (NetNames.ports v) /\
    NetNames.connection t r v (code (2+j)%nat)=NetNames.wire t (nth j (args (item r)) 0).
  Proof.
    intros S A N L. unfold numbered in N. apply andb_true_iff in N as [_ N].
    assert (I:In j (seq 0 (arity v))) by (apply in_seq;lia).
    pose proof (proj1 (forallb_forall _ _) N j I) as E.
    split.
    - unfold NetNames.ports. apply in_or_app. left.
      exact (placed_arg _ _ L).
    - destruct j as [|[|[|[|[|[|j]]]]]];[ | | | | | |lia];
       match goal with H:position _ ?n=true |- _ =>exact (decoded t r v (code (2+n)%nat) n A H) end.
  Qed.
  Lemma out_pin t r v:
    arity v=length (args (item r)) -> numbered v=true ->
    function (usage v)<>Passive ->
    In (node v) (NetNames.ports v) /\
    NetNames.connection t r v (node v)=NetNames.wire t (dest (item r)).
  Proof.
    intros A N D. unfold numbered,output_ok in N. apply andb_true_iff in N as [N _].
    assert (H:negb (driver v=?0) && (2 <? node v) && (2+Cut.code (arity v) <? node v)=true).
    { destruct (function (usage v));[contradiction|exact N|exact N|exact N]. }
    rewrite !andb_true_iff,negb_true_iff in H. destruct H as [[J X] Y].
    split.
    - unfold NetNames.ports. apply in_or_app. right. rewrite J. now left.
    - unfold NetNames.connection. rewrite <-A,(gt _ _ X),(gt _ _ Y).
      unfold node. now rewrite Uint63.eqb_refl.
  Qed.
  Theorem attach t r v out j i:
    (length (args (item r))<=6)%nat -> directory t -> arity v=length (args (item r)) ->
    function (usage v)=behavior (item r) -> driver v=Cut.code out ->
    numbered v=true -> port (item r) out j i ->
    In (code j) (NetNames.ports v) /\ NetNames.connection t r v (code j)=NetNames.wire t i.
  Proof.
    intros S D A F O N P. destruct P as [| |j L|B].
    - split;[left;reflexivity|]. rewrite primary by (first [exact D|reflexivity]). reflexivity.
    - split;[right;left;reflexivity|]. rewrite primary by (first [exact D|reflexivity]). reflexivity.
    - apply argument;[lia|exact A|exact N|now rewrite A].
    - unfold code. rewrite <-O. apply out_pin;[exact A|exact N|now rewrite F].
  Qed.
  Lemma seen v i:NetNames.visible v=true -> In i (NetNames.ports v) ->
    exists p,In p (geometry v) /\ Contact.terminal p=i.
  Proof.
    unfold NetNames.visible. intros H I. apply andb_true_iff in H as [_ H].
    pose proof (proj1 (forallb_forall _ _) H _ I) as L. apply existsb_exists in L as [p [P E]].
    exists p. exact (conj P (proj1 (Uint63.eqb_spec _ _) E)).
  Qed.
  Local Transparent plan.
  Theorem six:forallb (fun r=>Nat.leb (length (args (item r))) 6) plan=true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque plan.
  Theorem bind t r v leaf:directory t -> In r plan -> (tag r=?0)=false ->
    v=abstract (master_of r) leaf -> In v CellLibrary.table -> NetNames.visible v=true ->
    forall j i,port (item r) (Spice.port (silicon leaf)) j i ->
      (i <? 120000)=true /\
      NetNames.connection t r v (code j)=NetNames.wire t i /\
      exists p,In p (geometry v) /\ Contact.terminal p=code j.
  Proof.
    intros D I K A H V j i P. split;[exact (limit _ _ _ _ I P)|].
    destruct (cell r I K) as [_ [F L]].
    assert (B:(length (args (item r))<=6)%nat).
    { exact (proj1 (Nat.leb_le _ _) (proj1 (forallb_forall _ _) six r I)). }
    assert (E:usage v=master_of r) by (rewrite A;reflexivity).
    assert (O:driver v=Cut.code (Spice.port (silicon leaf))) by (rewrite A;reflexivity).
    rewrite <-E in F,L.
    destruct (attach t r v _ _ _ B D L F O (selected _ H) P) as [S W].
    exact (conj W (seen _ _ V S)).
  Qed.
End PinMap.
