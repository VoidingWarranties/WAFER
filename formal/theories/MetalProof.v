(* SPDX-License-Identifier: Apache-2.0 *)
(* Joint form of the physical result, including both external behaviour
   and internal wire and electrode correspondence. *)
From Sable Require Export MacroRun.
From Coq Require Import List Bool Uint63.
Import ListNotations CellLogic Contact Connectivity.
Module MetalProof.
  Import RouteScene SwitchMacro PlanRows.
  Local Open Scope uint63_scope.
  Local Opaque plan PowerModel.circuit PlacedLibrary.at_index.
  Definition conductors b R:=forall v,
    (forall p,In p (metal b) -> exists! d,Potential.has (metal b) R v p d) /\
    (forall p q x,path (metal b) R p q -> Potential.has (metal b) R v p x ->
             Potential.has (metal b) R v q x) /\
    forall p i,named b i p -> Potential.has (metal b) R v p (net b v i).
  Definition device b q vs r a v:=
    let d:=Format.item r in
    placed b r a /\ mask b r v /\
    PlacedLibrary.at_index (Format.tag r)=Some (master_of r,v) /\
    LeafSummary.realizes (master_of r) v /\
    LibraryIndex.view_at (Format.tag r)=LeafSummary.abstract (master_of r) v /\
    bound b r a v /\ internal b r a v /\
    CellSamples.actual (LeafSummary.silicon v) d (stored q) (signals b vs).
  Definition marked_clock b r v h:=
    net b v (RouteSeal.source r)=false /\ net b h (RouteSeal.source r)=true /\
    ~ClockTree.chain plan (nth 1 (args (Format.item r)) 0).
  Definition instances b:=forall q ps vs hs,trace b q ps vs hs ->
    (forall r a,placed b r a -> In r plan /\ (Format.tag r=?0)=false) /\
    (forall r,In r plan -> (Format.tag r=?0)=false -> exists a v,device b q vs r a v) /\
    (forall r,In r plan -> (Format.tag r=?0)=true ->
        NetNames.wire (nets b) (RouteSeal.target r)=NetNames.wire (nets b) (RouteSeal.source r)) /\
    forall r,In r plan -> behavior (Format.item r)=Rising ->
      Forall2 (marked_clock b r) vs hs.
  Definition matches b R:=forall q ps h u,MacroRun.interval b R q ps h u <->
    h=GateDialogue.history PowerModel.circuit q ps /\ WireLevels.agrees u (CutState.after q ps).
  Definition package b:=
    RouteScene.read b /\ instances b /\
    (forall i,(i <? 45)=true -> exists p,pin b i p) /\
    (forall q ps,exists vs hs,trace b q ps vs hs) /\
    forall R,interpretation R -> conductors b R /\ matches b R /\ MacroHistory.equivalent b R.
  Lemma voltages b R:RouteScene.read b -> interpretation R -> conductors b R.
  Proof.
    intros B H v. pose proof (graph _ B) as G.
    split.
    - intros p P. destruct (Potential.total _ _ v G H _ P) as [d T].
      exists d. split;[exact T|]. intros c W. exact (Potential.unique _ _ v G H _ _ _ T W).
    - split;[exact (Potential.same _ _ _)|].
      intros p i [L [I E]]. exact (Potential.wire _ _ _ G H _ _ _ (directory _ B) L I E).
  Qed.
  Lemma devices b:RouteScene.read b -> instances b.
  Proof.
    intros B q ps vs hs T. split;[exact (identity b B)|]. split.
    - intros r I K. destruct (extracted b B _ I K) as [a [v [A [M [X [C [V [L H]]]]]]]].
      pose proof (proj1 (proj2 T) _ _ A) as E. unfold SwitchMacro.device in E. rewrite X in E.
      exists a,v. exact (conj A (conj M (conj X (conj C (conj V (conj L (conj H E))))))).
    - split.
      + intros r I K. exact (RouteSeal.alias _ _ (directory b B) I K).
      + intros r I E.
        pose proof (proj2 (proj1 (SwitchMacro.refine _ B _ _ _ _) T)) as Y.
        exact (SwitchMacro.change _ _ _ _ Y (fun _ _ _ F=>ClockPhases.sample _ _ _ r F I E)).
  Qed.
  Theorem checked b:RouteScene.read b -> package b.
  Proof.
    intros B. split;[exact B|]. split;[exact (devices b B)|].
    split;[exact (pads b B)|]. split;[exact (total b B)|].
    intros R H. exact (conj (voltages b R B H)
      (conj (MacroRun.exact_interval _ _ B H) (MacroHistory.exactly _ _ B H))).
  Qed.
  Theorem routed:exists b,package b.
  Proof. destruct layout as [b B]. exists b. exact (checked b B). Qed.
End MetalProof.
