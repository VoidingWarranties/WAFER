(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolve the active-low clear of each IHP register to the output of a
   placed tie-high. The endpoints are translated shapes in the final GDS. *)
From WAFER Require Export MetalProof.
From Coq Require Import List Bool Uint63 Lia.
Import ListNotations CellLogic Contact Connectivity.
Module IhpRouting.
  Import Format PlanRows RouteScene.
  Local Open Scope uint63_scope.
  Local Opaque plan LibraryIndex.view_at PlacedLibrary.at_index master_of.
  Definition electrode b r a j p :=
    let v := LibraryIndex.view_at (tag r) in
    placed b r a /\ exists m, In m (LeafSummary.geometry v) /\
      terminal m = PortRules.code j /\ NetNames.place (nets b) r v a m = p.
  Definition wired b r :=
    exists t a c leaf p q,
      In t plan /\ IhpReset.tie t = true /\ RouteSeal.target t = IhpReset.pin r /\
      PlacedLibrary.at_index (tag t) = Some (master_of t,leaf) /\
      electrode b r a 4%nat p /\
      electrode b t c (Spice.port (LeafSummary.silicon leaf)) q /\
      named b (IhpReset.pin r) p /\ named b (IhpReset.pin r) q /\
      forall R, interpretation R -> path (metal b) R p q.
  Lemma joined b i p q : read b -> named b i p -> named b i q ->
    forall R, interpretation R -> path (metal b) R p q.
  Proof.
    intros B [L [P X]] [_ [Q Y]] R H.
    pose proof (WireLevels.live _ _ (directory b B) L) as N.
    assert (U:terminal p <> 0) by congruence.
    assert (V:terminal q <> 0) by congruence.
    apply (proj2 (proj2 (graph b B R H) p q P Q U V)). congruence.
  Qed.
  Theorem reset_connection b : read b -> forall r, In r plan ->
    behavior (item r) = Rising -> wired b r.
  Proof.
    intros B r I E.
    destruct (IhpReset.driver r I E) as [A [t [T [K D]]]].
    destruct (IhpReset.kind t K) as [J F].
    assert (L:(tag r =? 0) = false).
    { destruct (tag r =? 0) eqn:H; [|reflexivity].
      destruct (PlanRows.alias _ I H) as [X _]. rewrite E in X. discriminate. }
    destruct (extracted b B r I L) as [a [v [P [_ [_ [_ [_ [X _]]]]]]]].
    destruct (extracted b B t T J) as [c [w [Q [_ [W [_ [_ [Y _]]]]]]]].
    assert (S:(2 < length (args (item r)))%nat) by (rewrite A; auto).
    assert (U:behavior (item t) <> Passive) by (rewrite F; discriminate).
    destruct (X _ _ (PinMap.arg _ _ 2 S)) as [p [M [Z G]]].
    destruct (Y _ _ (PinMap.drive _ _ U)) as [q [N [V H]]].
    unfold RouteSeal.target in D. rewrite D in H.
    exists t,a,c,w,(NetNames.place (nets b) r (LibraryIndex.view_at (tag r)) a p),
      (NetNames.place (nets b) t (LibraryIndex.view_at (tag t)) c q). split; [exact T|]. split; [exact K|]. split; [exact D|].
    split; [exact W|]. split; [split; [exact P|exists p; exact (conj M (conj Z eq_refl))]|].
    split; [split; [exact Q|exists q; exact (conj N (conj V eq_refl))]|].
    split; [exact G|]. split; [exact H|]. exact (joined b _ _ _ B G H).
  Qed.
  (* Count actual storage cells, and check that no pair of their clear
     electrodes shares a component, even after resolving pad aliases. *)
  Definition rising r :=
    match behavior (item r) with Rising => true | _ => false end.
  Lemma rising_spec r : rising r = true -> behavior (item r) = Rising.
  Proof. unfold rising. destruct (behavior (item r)); try discriminate. reflexivity. Qed.
  Definition flops := filter rising plan.
  Definition pins := map IhpReset.pin flops.
  Definition labels := map (fun i => 1+i) pins.
  Definition bank b := length flops = 619%nat /\
    NoDup (map (NetNames.wire (nets b)) pins) /\ Forall (wired b) flops.
  Example counted : length flops = 619%nat.
  Proof. vm_compute. reflexivity. Qed.
  Example internal : forallb (fun i => negb (i <? Format.first)) pins = true.
  Proof. vm_compute. reflexivity. Qed.
  Example distinct : nodup RouteSeal.eq_int labels = labels.
  Proof. vm_compute. reflexivity. Qed.
  Theorem registers b : read b -> bank b.
  Proof.
    intro B. split; [exact counted|]. split.
    - assert (M:map (NetNames.wire (nets b)) pins = labels).
      { unfold labels. apply map_ext_in. intros i I.
        pose proof (proj1 (forallb_forall _ _) internal _ I) as H.
        apply negb_true_iff in H. unfold NetNames.wire. now rewrite H. }
      rewrite M,<-distinct. apply NoDup_nodup.
    - apply Forall_forall. intros r I.
      destruct (proj1 (filter_In rising r plan) I) as [J K].
      exact (reset_connection b B r J (rising_spec r K)).
  Qed.
End IhpRouting.
