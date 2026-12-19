(* SPDX-License-Identifier: Apache-2.0 *)
(* Byte sources, fresh installation, native start or named invocation,
   actual powered gates and the hierarchically checked macro. *)
From Sable Require Export SiliconExecution BootLaunch Examples.
From Wasm Require Import datatypes operations instantiation_spec.
From Coq Require Import List NArith.
Import ListNotations World.
Module SiliconSource.
  Local Opaque BootSource.rom BootSource.store BootSource.inst BootLaunch.loaded
    BootLaunch.machine PowerModel.circuit Sequential.stream Sequential.tick.
  Section Program.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition origin (s:store) d rom b is es vs u i exps start key addr :=
      Binary.source rom b /\ Mvp.typing (Binary.ast b) is es /\
      Catalog.linked s d (Binary.ast b) is vs /\
      instantiate hf h s (Binary.ast b) vs (u,i,exps,start) /\ Exports.bound key addr exps start.
    Lemma package imports (s:store) d cap rom b is es vs u i exps start key j args r :
      Install.run s d cap rom=Install.Success b is es vs (u,i,exps,start) ->
      Deploy.fits imports s rom b is vs ->
      Exports.first (Binary.ast b) es key j args r -> Deploy.native is j ->
      let p:=Deploy.installed s rom b is vs u j args in let addr:=Deploy.target s b vs j in
      origin s d rom b is es vs u i exps start key addr /\
      @Initial.ready hf imports p u (image p) args addr r.
    Proof.
      intros H K T N p addr.
      destruct (Deploy.prepare h x _ _ _ _ _ _ _ _ _ _ _ _ _ H K) as [B [U [L [V _]]]].
      destruct (Exports.ready h x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H K T N) as [W R].
      exact (conj (conj B (conj U (conj L (conj V W)))) R).
    Qed.
    Theorem closed (s:store) d cap rom b is es vs u i exps start key j args r :
      Install.run s d cap rom=Install.Success b is es vs (u,i,exps,start) ->
      Deploy.fits false s rom b is vs ->
      Exports.first (Binary.ast b) es key j args r -> Deploy.native is j ->
      let p:=Deploy.installed s rom b is vs u j args in let addr:=Deploy.target s b vs j in
      origin s d rom b is es vs u i exps start key addr /\
      SiliconExecution.physical /\ forall q (reset:Processor.inputs),
        Bits.single (reset RstN)=false ->
        Behavior.closed h x p r (SiliconExecution.pins q reset) u (image p) args addr.
    Proof.
      intros H K T N p addr.
      destruct (package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H K T N) as [O R].
      exact (conj O (SiliconExecution.local h x _ _ _ _ _ _ R)).
    Qed.
    Theorem hosted (s:store) d cap rom b is es vs u i exps start key j args r run trap :
      Install.run s d cap rom=Install.Success b is es vs (u,i,exps,start) ->
      Deploy.fits true s rom b is vs ->
      Exports.first (Binary.ast b) es key j args r -> Deploy.native is j ->
      let p:=Deploy.installed s rom b is vs u j args in let addr:=Deploy.target s b vs j in
      External.contract h p run trap ->
      origin s d rom b is es vs u i exps start key addr /\
      SiliconExecution.physical /\ forall q (reset:Processor.inputs),
        Bits.single (reset RstN)=false ->
        Behavior.refines h (Mailbox.external rom (mut p) run) Mailbox.wrap true p r
          (SiliconExecution.pins q reset) x u (image p) (Initial.begin_at args addr).
    Proof.
      intros H K T N p addr C.
      destruct (package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H K T N) as [O R].
      exact (conj O (SiliconExecution.hosted h x _ _ _ _ _ _ run trap R C)).
    Qed.
  End Program.

  Definition executes p r s args addr :=
    forall q (reset:Processor.inputs), Bits.single (reset RstN)=false ->
      Behavior.closed ClosedSource.E.host_instance tt p r (SiliconExecution.pins q reset)
        s (image p) args addr.
  Theorem boot xs n ys :
    BootMemory.blob xs -> (n<2^32)%N -> BootMemory.blob ys ->
    SiliconExecution.physical /\
    exists b es,BootSource.checked b es /\ BootLaunch.launched b xs n ys /\
      executes (BootLaunch.machine b xs n ys) BootSource.result (BootLaunch.loaded b xs ys)
        (BootLaunch.arguments xs n ys) O.
  Proof.
    intros X N Y. destruct (BootLaunch.arbitrary _ _ _ X N Y) as [b [es [U V]]].
    destruct (SiliconExecution.local ClosedSource.E.host_instance tt _ _ _ _ _ _
        (BootLaunch.ready _ _ _ _ V)) as [G R].
    exact (conj G (ex_intro _ b (ex_intro _ es (conj U (conj V R))))).
  Qed.
  Theorem concrete rom j args r :
    ClosedSource.invocation rom j args r ->
    SiliconExecution.physical /\ exists b s,Binary.source rom b /\
      executes (ClosedSource.program rom b s j args) r s args
        (Deploy.target instantiation_func.empty_store_record b [] j).
  Proof.
    intros [b [s [i [exps [X [_ V]]]]]].
    destruct (SiliconExecution.local ClosedSource.E.host_instance tt _ _ _ _ _ _ V) as [G R].
    split;[exact G|]. exists b,s. now split.
  Qed.
End SiliconSource.
