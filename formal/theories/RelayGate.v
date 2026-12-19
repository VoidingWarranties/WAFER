(* SPDX-License-Identifier: Apache-2.0 *)
(* Agreement between live WasmCert installation and the finite
   response format sent by the immutable Wasm evaluator. *)
From Sable Require Export RelayCatalog TreeClient TreeProfile.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayGate.
  Import EchoHost RelayWorld RelayCatalog.
  Local Open Scope N_scope.
  Local Opaque Binary.decode Mvp.examine Catalog.link Claims.link
    Instantiate.built Install.run Receipt.cap Receipt.events.
  Definition short xs:=(Declarations.len xs<=?BootMemory.limit) && forallb (fun x=>x<?256) xs.
  Lemma blob xs:short xs=true -> BootMemory.blob xs.
  Proof.
    unfold short. rewrite andb_true_iff,N.leb_le,forallb_forall.
    intros [A B]. split;[exact A|]. apply Forall_forall. intros x H. apply N.ltb_lt,B,H.
  Qed.
  Definition input xs t:=short xs && (count t<?2^32) && short (catalog t).
  Lemma stream xs t:input xs t=true -> TreeProfile.input xs (count t) (catalog t).
  Proof.
    unfold input. rewrite !andb_true_iff,N.ltb_lt. intros [[A B] C].
    exact (conj (blob _ A) (conj B (blob _ C))).
  Qed.
  Definition sized e (v:@Install.status hf):=match v with
    | Install.Failed _=>true
    | Install.Success b is _ _ _=>match Claims.link e (Binary.ast b) is with
        | Some us=>Declarations.len (Journal.rows b us)<=?Receipt.events
        | None=>false end end.
  Definition aligned (v:@Install.status hf):=match v with
    | Install.Success b _ _ _ (_,_,_,st)=>
      match Binary.start b,st with Some _,Some _|None,None=>true|_,_=>false end
    | _=>true end.
  Definition check b:=
    let w:=prior b in let xs:=source b in let t:=advice b in
    input xs t && include_all xs t && aligned (verdict b) &&
    match CatalogBytes.decode (count t) (catalog t) with
    | Some e=>agrees (live w) (public w t) e && sized e (verdict b)
    | _=>false end.
  Definition resolved w xs t v:=
    aligned v=true /\ TreeProfile.input xs (count t) (catalog t) /\
    exists e,CatalogBytes.decode (count t) (catalog t)=Some e /\
      Claims.synced (live w) (public w t) e /\
      TreeClient.permits (live w) (public w t) e xs service v.
  Theorem grant s d e xs v:Claims.synced s d e ->
    @Install.spec hf service s d Receipt.cap xs v -> sized e v=true ->
    TreeClient.permits s d e xs service v.
  Proof.
    intros K V G. destruct v as [r|b is es vs z].
    - now left.
    - cbn [sized] in G. destruct (Claims.link e _ _) as [us|] eqn:E;[|discriminate].
      apply N.leb_le in G.
      pose proof (Claims.linking s d e (Binary.ast b) is K) as U.
      destruct V as [A [C I]]. rewrite (proj2 (Catalog.accepts _ _ _ _ _) C),E in U.
      pose proof (proj2 (Instantiate.exact service [] s _ vs is es z
        (proj2 (proj2 A)) (proj2 C)) I) as M.
      unfold Instantiate.run in M. destruct (Instantiate.bounds _ _ _);[|discriminate].
      injection M as <-.
      exists us. exact (conj (conj U (conj E (conj A (conj C I)))) (conj G eq_refl)).
  Qed.
  Theorem sound w xs t v:@Install.spec hf service (live w) (directory w) Receipt.cap xs v ->
    check (Boot w xs t v)=true -> resolved w xs t v.
  Proof.
    intros H. unfold check. cbn [prior source advice verdict].
    rewrite !andb_true_iff. intros [[[P Q] R] L].
    destruct (CatalogBytes.decode _ _) as [e|] eqn:C;[|discriminate].
    apply andb_true_iff in L as [Y F]. apply RelayCatalog.exact in Y.
    split;[exact R|]. split;[now apply stream|]. exists e. split;[exact C|]. split;[assumption|].
    apply grant;[exact Y| |exact F].
    apply (proj1 (Install.exact service (history w) _ _ _ _ _)).
    rewrite (unchanged _ _ _ Q). now apply (proj2 (Install.exact service (history w) _ _ _ _ _)).
  Qed.
End RelayGate.
