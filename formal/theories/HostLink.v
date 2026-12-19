(* SPDX-License-Identifier: Apache-2.0 *)
(* Reconstruct concrete addresses without expanding a possibly
   oversized memory. On a checked grant no resolution can fail. *)
From Sable Require Export HostCatalog Receipt.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostLink.
  Local Open Scope N_scope.
  Local Notation s:=HostCatalog.store.
  Local Notation d:=HostCatalog.directory.
  Local Notation h:=EchoHost.service.
  Definition bindings e b:=Catalog.resolve (d e) (mod_imports (Binary.ast b)).
  Definition installed e xs b is es vs:=
    Install.run (s e) (d e) Receipt.cap xs=
    Install.Success b is es vs (Instantiate.built (s e) (Binary.ast b) vs).
  Definition checked e xs b is es us:=Compact.predict e Receipt.cap xs=Compact.Prepared b is es us.
  Theorem valid e xs b is es vs:installed e xs b is es vs ->
    Install.accepted h (s e) (d e) Receipt.cap xs b is es vs
      (Instantiate.built (s e) (Binary.ast b) vs).
  Proof. intro J. exact (proj1 (Install.exact h [] _ _ _ _ _) J). Qed.
  Lemma unique e xs b is es vs:installed e xs b is es vs -> bindings e b=Some vs.
  Proof.
    intro J. apply Catalog.named. exact (proj1 (proj1 (proj2 (valid _ _ _ _ _ _ J)))).
  Qed.
  Theorem complete e xs b is es us:checked e xs b is es us ->
    exists vs,bindings e b=Some vs /\ installed e xs b is es vs /\
      Forall2 (Claims.refers (s e) (d e) e) vs us.
  Proof.
    intros J.
    destruct (proj1 (Compact.decides _ _ _ (HostCatalog.agreement e) _ _ _) J)
      as [vs [T [_ L]]].
    exists vs. exact (conj (unique _ _ _ _ _ _ L) (conj L T)).
  Qed.
  Theorem agreed e xs b is es us vs:checked e xs b is es us -> bindings e b=Some vs ->
    installed e xs b is es vs.
  Proof.
    intros J L. destruct (complete _ _ _ _ _ _ J) as [ws [K [U _]]].
    rewrite K in L. injection L as <-. exact U.
  Qed.
End HostLink.
