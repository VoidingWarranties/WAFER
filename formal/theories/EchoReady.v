(* SPDX-License-Identifier: Apache-2.0 *)
(* Reset and reentry for any well-typed function address, including
   direct calls to exported imports and imported start functions. *)
From Sable Require Export EchoChoice.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoReady.
  Local Open Scope N_scope.
  Import HostModule EchoChoice.
  Local Notation idx a:=(N.of_nat (Session.index a)).
  Local Notation store:=EchoHost.store.
  Record invocation g a (s:store) m:Prop:=Invocation {
    prepared:@Procedures.prepared EchoHost.hf true (cpu g a) s;
    heap:World.objects (cpu g a) s m;
    arguments:NativeCall.arguments m 0 (Session.args a);
    header:exists count n top,Launch.header m (idx a) count n top
  }.
  Lemma shape g:ready g ->
    StoreShape.shape (final g) (Allocation.fresh (initial g) (ast g) (bindings g))
      (Deploy.context (ast g) (imports g)).
  Proof.
    intro R. pose proof (StoreShape.retain _ _ _ _
      (HostPatch.preserve _ _ _ (initialized _ R)) (objects _ R)) as Q.
    rewrite HostPatch.fresh in Q. exact Q.
  Qed.
  Lemma dictionary g a:ready g -> signature g a ->
    @Procedures.prepared EchoHost.hf true (cpu g a) (final g).
  Proof.
    intros R X.
    destruct (HostLink.valid _ _ _ _ _ _ (accepted _ R)) as [[E _] [[_ T] _]].
    destruct (fits _ R) as [H K Y F].
    destruct (Deploy.specification _ _ _ (proj1 (typed _ R))) as [D [L _]].
    pose proof (Descriptors.indices _ _ _ _ K) as U.
    apply (Descriptors.dictionary true (initial g) (final g) (bindings g) (idx a)
      (Session.args a) (code g) (file g) (imports g) (Deploy.types (ast g))
      E H K F D T (Segments.functions_stay _ _ _ (Segments.applied _ _ _ (initialized _ R)))).
    apply (Materialize.linked _ _ _ _ _ _ _ _ (shape _ R) (small _ _ R X)
      (Descriptors.types _ _ _ _ K) U L).
    exact (proj1 (proj2 (typed _ R))).
  Qed.
  Theorem first g a:ready g -> signature g a ->
    invocation g a (final g) (image (cpu g a)).
  Proof.
    intros R X. pose proof (shape _ R) as Q.
    constructor.
    - exact (dictionary _ _ R X).
    - apply (Materialize.objects _ _ _ _ _ _ _ _ Q).
    - apply Rows.input.
    - pose proof (Materialize.header _ _ _ _ (Session.args a)
        (Descriptors.rows (file g) (imports g) (Deploy.types (ast g)))
        (Binary.maps (file g)) Q (small _ _ R X)) as K.
      eexists _,_,_. exact K.
  Qed.
  Lemma identical g a b:ready g -> signature g a -> signature g b ->
    Rearm.same (cpu g a) (cpu g b).
  Proof.
    intros R X Y. exact (Rearm.identical (final g)
      (Allocation.fresh (initial g) (ast g) (bindings g)) (Deploy.context (ast g) (imports g))
      (code g) (Descriptors.rows (file g) (imports g) (Deploy.types (ast g))) (Binary.maps (file g))
      _ (Session.args a) _ (Session.args b) (small _ _ R X) (small _ _ R Y)).
  Qed.
  Theorem again g a b (s:store) m:ready g -> signature g a -> signature g b ->
    @Procedures.prepared EchoHost.hf true (cpu g a) s -> World.objects (cpu g a) s m ->
    BoundedPort.bounded m ->
    invocation g b s (Rearm.rearm (cpu g b) m (Session.args b)).
  Proof.
    intros R X Y P H [n [top [L [U Z]]]]. pose proof (identical _ _ _ R X Y) as E.
    destruct (header _ _ _ _ (first _ _ R Y)) as [k [i [j [D T V _]]]].
    constructor.
    - exact (Rearm.dictionary E _ _ P).
    - exact (Rearm.heap _ _ _ _ _ _ E V H).
    - apply Rearm.inputs.
    - exists k,n,top. constructor;[exact D|exact T|now apply Rearm.entry|].
      split;[exact L|]. split;[exact U|now rewrite Rearm.changed by lia].
  Qed.
  Definition root g a (s:store) m:=
    @Initial.ready EchoHost.hf true (cpu g a) s m (Session.args a) (addr g a) (Session.result a).
  Definition callback g a (s:store):=
    nth_error (s_funcs s) (addr g a)=Some
      (FC_func_host (EchoReply.signature (Session.args a) (Session.result a)) tt).
  Lemma addressed g a:ready g -> signature g a ->
    nth_error (inst_funcs (inst (cpu g a))) (N.to_nat (idx a))=Some (addr g a).
  Proof. intros R T. rewrite Nat2N.id. exact (address _ _ R T). Qed.
  Theorem dispatch g a (s:store) m:ready g -> signature g a -> invocation g a s m ->
    root g a s m \/ callback g a s.
  Proof.
    intros R T [P H I [k [n [top V]]]].
    pose proof (addressed _ _ R T) as J.
    destruct (Links.direct _ _ (Procedures.linked _ _ _ P) _ _ _ T)
      as [j [cl [r [L [F [E _]]]]]].
    assert (j=addr g a) by (rewrite Nat2N.id in J;congruence). subst j.
    destruct (Procedures.lookup _ _ _ P _ _ _ (Session.result a) _ (small _ _ R T) J F E)
      as [ts es d x z G _|fn d _ G].
    - left. constructor;[exact P|exact H|exact I|].
      exists (idx a),k,n,top,ts,es. exact (conj V (conj J G)).
    - right. destruct fn. exact G.
  Qed.
End EchoReady.
