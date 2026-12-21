(* SPDX-License-Identifier: Apache-2.0 *)
(* Existing Wasm store, typed imports, directly re-exported functions
   and starts. The new client uses the floor and contact interpretation
   in the original digital macro theorem. *)
From WAFER Require Export HostedScope ReleaseProof.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedSystem.
  Local Open Scope N_scope.
  Import TreeBench.
  Local Opaque PowerModel.circuit TreeGuardRun.output TreeGuardRun.latch GateDialogue.history
    TreeEnvironment.decision TreeEnvironment.commit Install.run TreeDock.wire.
  Section Host.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context (x:X) (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory)
      (e:Claims.env) (xs:list N) (n:N) (ys:list N).
    Local Notation decision:=(TreeEnvironment.decision s d e xs).
    Local Notation commit:=(TreeEnvironment.commit s d e xs).
    Local Notation boot:=(PanelBoot.boot floor R xs n ys).
    Local Notation ended:=TreeHandoff.ended.
    Local Notation close:=(PanelEnvironment.close floor R s d e xs).
    Definition application y l m a c b is es vs:=
      let g:=HostedEntry.Guest s xs b is es vs in
      c=0 /\ commit a c=HostedEntry.final g /\
      (exists k,close y l m a c k) /\
      forall k,close y l m a c k ->
      forall run trap,Deploy.fits true s xs b is vs ->
        HostedGuard.service g h run trap -> HostedGuard.remains run ->
        HostedEntry.ready g /\
        HostedPanel.contract floor R g h run x y (Panel.plus l k) (approved m b) /\
        HostedScope.contract floor R g h run x y (Panel.plus l k) (approved m b).
    Definition profile:=forall y ds ps u a c l b is es vs z,
      TreeHandoff.bounded ds -> boot y ds ps u a (Some c) l ->
      decision a c=Some (Install.Success b is es vs z) ->
      application y l (ended y ps u) a c b is es vs.
    Theorem correct:RouteScene.read floor -> Connectivity.interpretation R ->
      TreeProfile.input xs n ys -> CatalogBytes.decode n ys=Some e -> Claims.synced s d e -> profile.
    Proof.
      intros B H I C K y ds ps u a c l b is es vs z L F Y.
      pose proof (proj1 (PanelBoot.exact _ _ _ _ _ B H _ _ _ _ _ _) (ex_intro _ l F)) as Z.
      pose proof (proj1 (TreeEnvironment.observed h x s d e xs n ys I C K _ _ _ _ _ _ L Z)) as A.
      unfold TreeEnvironment.application in A. rewrite Y in A.
      destruct A as [E [V [J [[_ Q] _]]]].
      destruct (PanelEnvironment.correct floor R h x s d e xs n ys B H I C K) as [j T].
      destruct (proj1 (proj2 (T y ds L)) _ _ _ _ _ F) as [_ [_ [U _]]].
      split;[exact E|]. split;[exact J|]. split;[exact U|].
      intros k [_ P] run trap D S M. unfold PanelEnvironment.reply in P. rewrite Y in P.
      pose proof (HostedEntry.installed h x _ _ _ _ _ _ _ _ _
        (TreeClient.success s d e xs h x _ _ _ _ _ V) D) as W.
      split;[exact W|].
      split;[|exact (HostedScope.any floor R _ h run x B H W trap S M _ _ _ P Q)].
      exact (HostedPanel.correct floor R _ h run x B H trap W S M _ _ _ P Q).
    Qed.
  End Host.
  Definition clients b R:=forall xs n ys,TreeProfile.input xs n ys ->
    forall (hf:eqtype.Equality.type) (h:host hf) x (s:store_record (eqtype.Equality.sort hf)) d e,
    CatalogBytes.decode n ys=Some e -> Claims.synced s d e -> profile b R h x s d e xs n ys.
  Definition implements b R:=ReleaseProof.implements b R /\ clients b R.
  Theorem system b R:RouteScene.read b -> Connectivity.interpretation R -> implements b R.
  Proof.
    intros B H. split;[exact (ReleaseProof.system _ _ B H)|].
    intros xs n ys I hf h x s d e C K. exact (correct b R h x s d e xs n ys B H I C K).
  Qed.
  Theorem wafer:TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      implements b (fun p q=>Contact.possible p q=true) /\
      forall R,Connectivity.interpretation R -> implements b R.
  Proof.
    destruct ReleaseProof.wafer as [G [F [b [M _]]]].
    split;[exact G|]. split;[exact F|]. exists b. split;[exact M|].
    split;[exact (system _ _ (proj1 M) Connectivity.possible_interpretation)|].
    intros R H. exact (system _ _ (proj1 M) H).
  Qed.
End HostedSystem.
