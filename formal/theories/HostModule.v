(* SPDX-License-Identifier: Apache-2.0 *)
(* Admission evidence for a candidate with an actual catalog.
   Only the compact fields of guest survive extraction. *)
From Sable Require Export HostImage EchoContract.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostModule.
  Local Open Scope N_scope.
  Record guest:=Guest {
    code:list N; env:Claims.env; file:Binary.file;
    imports:list extern_t; exports:list extern_t; bindings:list v_ext
  }.
  Definition ast g:=Binary.ast (file g).
  Definition pool g:=HostCatalog.contents (env g).
  Definition initial g:=HostCatalog.store (env g).
  Definition final g:=Instantiate.after (initial g) (ast g) (bindings g).
  Definition directory g:=HostCatalog.directory (env g).
  Definition instance g:=HostPatch.instance (pool g) (ast g) (bindings g).
  Definition install xs e b is es:=
    match HostLink.bindings e b with
    | Some vs=>if HostFit.room (HostCatalog.contents e) xs b is vs
               then Some (Guest xs e b is es vs) else None
    | None=>None end.
  Definition types g:=tc_func_t (Deploy.context (ast g) (imports g)).
  Definition handle g:=EchoRam.handler CatalogBytes.scalar (types g).
  Definition machine g:=HostImage.cpu (pool g) (code g) (file g) (imports g) (bindings g).
  Definition valid g:=HostLink.installed (env g) (code g) (file g)
    (imports g) (exports g) (bindings g).
  Record ready g:Prop:=Ready {
    accepted:valid g;
    typed:Mvp.typing (ast g) (imports g) (exports g);
    fits:Deploy.fits true (initial g) (code g) (file g) (imports g) (bindings g);
    objects:HostPatch.shape (pool g) (ast g) (bindings g) (imports g);
    initialized:HostPatch.initialized (pool g) (ast g) (bindings g);
    images:Deploy.deployable true (initial g) (code g) (file g) (imports g) (bindings g) (final g)
  }.
  Theorem prepare xs e b is es vs:
    HostLink.installed e xs b is es vs -> HostFit.room (HostCatalog.contents e) xs b is vs=true ->
    ready (Guest xs e b is es vs).
  Proof.
    intros I R. destruct (HostLink.valid _ _ _ _ _ _ I) as [[_ [L Q]] [[_ T] A]].
    pose proof (HostFit.enough _ _ _ _ _ L R) as K. constructor.
    - exact I.
    - exact Q.
    - exact K.
    - exact (HostPatch.valid _ _ _ _ _ _ Q T K).
    - apply (Instantiate.exact EchoHost.service [] _ _ _ _ _ _ Q T) in A.
      unfold Instantiate.run in A. unfold HostPatch.initialized.
      change (Instantiate.bounds (HostCatalog.store e) (Binary.ast b) vs=true).
      destruct (Instantiate.bounds _ _ _);[reflexivity|discriminate].
    - unfold HostLink.installed,Instantiate.built in I.
      destruct (Deploy.prepare EchoHost.service [] true _ _ _ _ _ _ _ _ _ _ _ _ I K)
        as [_ [_ [_ [_ [_ [_ [_ [_ U]]]]]]]]. exact U.
  Qed.
  Theorem admitted xs e b is es us g:HostLink.checked e xs b is es us ->
    install xs e b is es=Some g -> ready g /\
      code g=xs /\ env g=e /\ file g=b /\ imports g=is /\ exports g=es.
  Proof.
    intros T. unfold install. destruct (HostLink.bindings _ _) as [vs|] eqn:J;[|discriminate].
    destruct (HostFit.room _ _ _ _ _) eqn:R;[|discriminate]. intro E. injection E as <-.
    split;[|now repeat split]. exact (prepare _ _ _ _ _ _ (HostLink.agreed _ _ _ _ _ _ _ T J) R).
  Qed.
  Theorem space xs e b is es us:HostLink.checked e xs b is es us ->
    (install xs e b is es=None <->
     exists vs,HostLink.installed e xs b is es vs /\
       HostFit.room (HostCatalog.contents e) xs b is vs=false).
  Proof.
    intro H. unfold install.
    destruct (HostLink.complete _ _ _ _ _ _ H) as [vs [J [I _]]]. rewrite J. split.
    - destruct (HostFit.room _ _ _ _ _) eqn:R;[discriminate|]. intros _. exists vs. now split.
    - intros [v [K L]]. rewrite (HostLink.unique _ _ _ _ _ _ K) in J.
      injection J as ->. now rewrite L.
  Qed.
  Lemma callback_types g:ready g -> length (types g)=length (inst_funcs (instance g)).
  Proof.
    intro R. exact (eq_sym (Forall2_length (StoreShape.funcs _ _ _ (objects _ R)))).
  Qed.
  Lemma count g idx args:ready g ->
    length (EchoTyped.types (machine g idx args))=length (inst_funcs (inst (machine g idx args))).
  Proof.
    intro R. pose proof (callback_types _ R) as C.
    unfold instance in C. rewrite HostPatch.fresh in C. exact C.
  Qed.
  Theorem service g idx args:
    External.contract EchoHost.service (machine g idx args) (handle g) EchoContract.failed.
  Proof. exact (EchoContract.contract _). Qed.
  Theorem total g i args s x m idx fp vs addr r fn n k:
    ready g ->
    @Procedures.prepared EchoHost.hf true (machine g i args) s ->
    nth_error (inst_funcs (inst (machine g i args))) (N.to_nat idx)=Some addr ->
    nth_error (s_funcs s) addr=Some (FC_func_host (EchoReply.signature vs r) fn) ->
    NativeCall.arguments m fp vs -> Launch.bounds m n k ->
    handle g x m idx fp (fp+N.of_nat (length vs))=
      Some (vs::x,m,HostReply.answer (EchoReply.result vs r)).
  Proof.
    intros R P A F I B.
    exact (EchoTyped.answered _ _ EchoContract.invert _ _ _ _ _ _ _ _ _ _ _ P (count _ _ _ R) A F I B).
  Qed.
End HostModule.
