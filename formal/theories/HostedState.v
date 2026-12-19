(* SPDX-License-Identifier: Apache-2.0 *)
(* Persistent precondition when the next entry can be local or a host.
   A request is checked against the original type of the selected name.
   The dynamic store can change on every call. *)
From Sable Require Export HostedEntry.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedState.
  Local Open Scope N_scope.
  Import HostedEntry.
  Local Notation idx a:=(N.of_nat (Session.index a)).
  Definition descriptor a m d:=
    FrameClock.provided m (idx a) d /\
    FrameClock.args d=History.len (Session.args a) /\
    FrameClock.result d=BlockStart.result (Session.result a) /\ FrameClock.entry d=0.
  Section Stores.
    Context {hf:eqtype.Equality.type} (g:@guest hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Record invocation a (s:store) m:Prop:=Invocation {
      prepared:@Procedures.prepared hf true (cpu g a) s;
      heap:World.objects (cpu g a) s m;
      arguments:NativeCall.arguments m 0 (Session.args a);
      header:exists count n top,Launch.header m (idx a) count n top
    }.
    Lemma dictionary a:ready g -> valid g a ->
      @Procedures.prepared hf true (cpu g a) (final g).
    Proof.
      intros R X. destruct (fits _ R) as [H K Y F].
      destruct (Deploy.specification _ _ _ (proj1 (checked _ R))) as [D [L _]].
      pose proof (Descriptors.indices _ _ _ _ K) as U.
      apply (Descriptors.dictionary true (prior g) (final g) (slots g) (idx a)
        (Session.args a) (text g) (file g) (needed g) (Deploy.types (ast g))
        (source _ R) H K F D (bound _ R) (functions _ R)).
      apply (Materialize.linked _ _ _ _ _ _ _ _ (shape _ R) (small _ _ R X)
        (Descriptors.types _ _ _ _ K) U L).
      exact (proj1 (proj2 (checked _ R))).
    Qed.
    Theorem first a:ready g -> valid g a -> invocation a (final g) (image (cpu g a)).
    Proof.
      intros R X. pose proof (shape _ R) as Q. constructor.
      - exact (dictionary _ R X).
      - apply (Materialize.objects _ _ _ _ _ _ _ _ Q).
      - apply Rows.input.
      - pose proof (Materialize.header _ _ _ _ (Session.args a)
          (Descriptors.rows (file g) (needed g) (Deploy.types (ast g)))
          (Binary.maps (file g)) Q (small _ _ R X)) as K.
        eexists _,_,_. exact K.
    Qed.
    Lemma identical a b:ready g -> valid g a -> valid g b ->
      Rearm.same (cpu g a) (cpu g b).
    Proof.
      intros R X Y. exact (Rearm.identical (final g) (instance g) (types g) (text g)
        (Descriptors.rows (file g) (needed g) (Deploy.types (ast g))) (Binary.maps (file g))
        _ (Session.args a) _ (Session.args b) (small _ _ R X) (small _ _ R Y)).
    Qed.
    Theorem again a b (s:store) m:ready g -> valid g a -> valid g b ->
      @Procedures.prepared hf true (cpu g a) s -> World.objects (cpu g a) s m ->
      BoundedPort.bounded m -> invocation b s (Rearm.rearm (cpu g b) m (Session.args b)).
    Proof.
      intros R X Y P H [n [top [L [U Z]]]]. pose proof (identical _ _ R X Y) as E.
      destruct (header _ _ _ (first _ R Y)) as [k [i [j [D T V _]]]].
      constructor.
      - exact (Rearm.dictionary E _ _ P).
      - exact (Rearm.heap _ _ _ _ _ _ E V H).
      - apply Rearm.inputs.
      - exists k,n,top. constructor;[exact D|exact T|now apply Rearm.entry|].
        split;[exact L|]. split;[exact U|now rewrite Rearm.changed by lia].
    Qed.
    Definition root a (s:store) m:=
      @Initial.ready hf true (cpu g a) s m (Session.args a) (addr g a) (Session.result a).
    Definition callback a (s:store) fn:=
      nth_error (s_funcs s) (addr g a)=Some
        (FC_func_host (Callback.signature (Session.args a) (Session.result a)) fn).
    Lemma addressed a:ready g -> valid g a ->
      nth_error (inst_funcs (inst (cpu g a))) (N.to_nat (idx a))=Some (addr g a).
    Proof. intros R T. rewrite Nat2N.id. exact (address _ _ R T). Qed.
    Theorem dispatch a (s:store) m:ready g -> valid g a -> invocation a s m ->
      root a s m \/ exists fn d,callback a s fn /\ descriptor a m d.
    Proof.
      intros R T [P H I [k [n [top V]]]].
      pose proof (addressed a R T) as J.
      destruct (Links.direct _ _ (Procedures.linked _ _ _ P) _ _ _ T)
        as [j [cl [r [L [F [E _]]]]]].
      assert (j=addr g a) by (rewrite Nat2N.id in J;congruence). subst j.
      destruct (Procedures.lookup _ _ _ P _ _ _ (Session.result a) _ (small _ _ R T) J F E)
        as [ts es d x z G _|fn d _ G B D S K _].
      - left. constructor;[exact P|exact H|exact I|].
        exists (idx a),k,n,top,ts,es. exact (conj V (conj J G)).
      - right. exists fn,d. split;[exact G|]. split.
        + exact (Procedures.provided _ _ _ _ (World.layout _ _ _ H) B).
        + split;[unfold History.len in *;now rewrite D,map_length|now split].
    Qed.
  End Stores.
End HostedState.
