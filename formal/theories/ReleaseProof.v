(* SPDX-License-Identifier: Apache-2.0 *)
(* Release theorem. The floor is read from the GDS stream. All paths
   use that floor, the fixed guard and the same connection relation,
   including over reset, boot, host service, start and later calls. *)
From WAFER Require Export PanelEnvironment PanelSystem MetalProof.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module ReleaseProof.
  Local Open Scope N_scope.
  Definition clients b R xs n ys:=forall (hf:eqtype.Equality.type) (h:host hf)
    (x:eqtype.Equality.sort (host_state h)) (s:store_record (eqtype.Equality.sort hf)) d e,
    CatalogBytes.decode n ys=Some e -> Claims.synced s d e ->
    PanelEnvironment.profile b R h x s d e xs n ys.
  Definition outcomes b R xs n ys:=
    EndToEnd.loader xs n ys /\
    PanelStartup.coverage b R xs n ys /\
    PanelSystem.finished b R xs n ys /\
    PanelSystem.open_calls b R xs n ys /\
    PanelSystem.acceptance b R xs n ys /\
    clients b R xs n ys.
  Definition implements b R:=forall xs n ys,TreeProfile.input xs n ys -> outcomes b R xs n ys.
  Theorem system b R:RouteScene.read b -> Connectivity.interpretation R -> implements b R.
  Proof.
    intros B H xs n ys I. split.
    - exact (proj1 (EndToEnd.implementation _ _ _ I)).
    - split;[exact (PanelStartup.precise _ _ _ _ _ B H I)|].
      split;[exact (PanelSystem.sound _ _ _ _ _ B H I)|].
      split;[exact (PanelSystem.partial _ _ _ _ _ B H I)|].
      split;[exact (PanelSystem.complete _ _ _ _ _ B H I)|].
      intros hf h x s d e C K.
      exact (PanelEnvironment.correct b R h x s d e xs n ys B H I C K).
  Qed.
  Theorem wafer:TreeGuardEnd.physical /\ EndToEnd.firmware /\
    exists b,MetalProof.package b /\
      implements b (fun p q=>Contact.possible p q=true) /\
      forall R,Connectivity.interpretation R -> implements b R.
  Proof.
    split;[exact TreeGuardEnd.exact|]. split;[exact TreeHost.admitted|].
    destruct MetalProof.routed as [b B]. exists b. split;[exact B|].
    split;[exact (system _ _ (proj1 B) Connectivity.possible_interpretation)|].
    intros R H. exact (system _ _ (proj1 B) H).
  Qed.
End ReleaseProof.
