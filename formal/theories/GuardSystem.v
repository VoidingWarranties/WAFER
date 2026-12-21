(* SPDX-License-Identifier: Apache-2.0 *)
(* The running guards here operate on serialized bytes. The store is
   invoked only for whole requests at the public backend interface. *)
From WAFER Require Export GuardTrace System.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module GuardSystem.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootLaunch.machine BootLaunch.loaded BootSource.store
    PowerModel.circuit Sequential.stream Sequential.tick.
  Section Transfer.
    Context {M:Type} (io:Peripheral.port M) (boot:bool) (m:M).
    Definition compatible:=forall q (reset:Processor.inputs),
      Bits.single (reset RstN)=false -> GuardTrace.guarantee io boot m (GateBoot.pins q reset).
    Definition cycle z:=
      exists q (reset:Processor.inputs) ps ds,Bits.single (reset RstN)=false /\
        GuardTrace.wired io boot GuardPort.zero m ds (GateBoot.pins q reset ps)
          (GuardTrace.Complete z).
    Definition protocol z:=
      exists q (reset:Processor.inputs) ps,Bits.single (reset RstN)=false /\
        Closed.conversation (Protection.limited boot io) m Peripheral.Idle (GateBoot.pins q reset ps) z.
    Lemma connection :
      Restriction.productive io m Peripheral.Idle PhysicalState.empty -> compatible.
    Proof.
      intros H q reset B.
      exact (GuardTrace.powered io boot _ q reset m Routed.ground PowerInstance.edge B H).
    Qed.
    Lemma implements z : compatible -> cycle z -> protocol z.
    Proof.
      intros C [q [r [ps [ds [B K]]]]]. exists q,r,ps. split;[exact B|].
      exact (proj2 (C _ _ B) _ _ _ K).
    Qed.
    Theorem reason z :
      Restriction.productive io m Peripheral.Idle PhysicalState.empty -> cycle z ->
      Frontier.observed io m Peripheral.Idle PhysicalState.empty z \/
      FailStop.refused io boot m Peripheral.Idle PhysicalState.empty z.
    Proof.
      intros P V. destruct (implements _ (connection P) V) as [q [reset [ps [B T]]]].
      apply FailStop.compare;[exact P|]. exists Sequential.cleared,ps.
      split;[exact GateDialogue.cold|]. unfold GateBoot.pins,SiliconExecution.pins in T.
      now rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge B) in T.
    Qed.
  End Transfer.
  Section Boot.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h))
      (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory)
      (e:Claims.env) (xs:list N) (n:N) (ys:list N).
    Theorem candidate :
      CatalogBytes.decode n ys=Some e -> Claims.synced s d e ->
      BootMemory.blob xs -> n<2^32 -> BootMemory.blob ys ->
      SiliconExecution.physical /\
      exists loader types,BootSource.checked loader types /\ BootLaunch.launched loader xs n ys /\
        let p:=BootLaunch.machine loader xs n ys in let io:=Driver.local_port p in
        compatible io true (image p) /\
        forall z,cycle io true (image p) z ->
        GateBoot.saved loader xs n ys z /\ System.answer h x s d e xs n ys loader z /\
        (Publication.observed loader xs n ys z \/
          FailStop.refused io true (image p) Peripheral.Idle PhysicalState.empty z).
    Proof.
      intros D S X B Y.
      destruct (System.candidate h x s d e xs n ys D S X B Y) as [P [l [es [K [L V]]]]].
      split;[exact P|]. exists l,es. split;[exact K|]. split;[exact L|].
      pose proof (BootLaunch.ready _ _ _ _ L) as A.
      pose proof (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _ A) as R.
      pose proof (connection _ true _ R) as C. split;[exact C|].
      intros z W. destruct (V z (implements _ _ _ _ C W)) as [I G].
      split;[exact I|]. split;[exact G|].
      destruct (reason _ _ _ _ R W) as [T|T];[left|now right].
      destruct (Journey.complete _ _ _ _ _ _ _ _ _ _ _ _ _
        (Driver.local ClosedSource.E.host_instance _ _)
        (Driver.ready ClosedSource.E.host_instance _ _ _ tt _ _ _ _ A) T)
        as [_ [y [u [out [last [_ [_ [_ [M _]]]]]]]]].
      apply GateBoot.valid;[exact L|exact (implements _ _ _ _ C W)|].
      destruct M as [[J _]|[[J _]|[[J _]|[_ [J _]]]]];try discriminate;lia.
    Qed.
  End Boot.
  Section Execution.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (pack:X->Snapshot.store->M) (unpack:M->Snapshot.store)
      (imports:bool) (p:program) (r:option value_type) (io:Peripheral.port M)
      (x:X) (st:store_record (eqtype.Equality.sort hf)) (m:Snapshot.store)
      (args:list value) (addr:funcaddr).
    Hypothesis support:Invocation.supports h pack unpack imports p r io.
    Hypothesis ready:@Initial.ready hf imports p st m args addr r.
    Lemma productive:Restriction.productive io (pack x m) Peripheral.Idle PhysicalState.empty.
    Proof.
      exact (Restriction.runnable _ _ _ _ _ _ x _ _ _ _
        (Invocation.service _ _ _ _ _ _ _ support) ready).
    Qed.
    Theorem guest : compatible io false (pack x m) /\
      forall z,cycle io false (pack x m) z -> Invocation.cycle io (pack x m) z /\
        (Behavior.outcome h io pack imports p r x st m (Initial.begin_at args addr) z \/
         FailStop.refused io false (pack x m) Peripheral.Idle PhysicalState.empty z).
    Proof.
      pose proof (connection _ false _ productive) as C.
      split;[exact C|]. intros z V. split;[exact (implements _ _ _ _ C V)|].
      destruct (reason _ _ _ _ productive V) as [Q|Q];[left|now right].
      exact (Behavior.specification _ _ _ _ _ _ _ _ _ _ _
        (proj2 (Journey.complete _ _ _ _ _ _ _ _ _ _ _ _ _
        (Invocation.service _ _ _ _ _ _ _ support) (Driver.ready _ _ _ _ _ _ _ _ _ ready) Q))).
    Qed.
    Theorem fault z :
      cycle io false (pack x m) z -> Closed.status z=10 ->
      (imports=true /\ exists q,Peripheral.region q=10 /\ In (Peripheral.Failed q) (Closed.log z)) \/
      FailStop.refused io false (pack x m) Peripheral.Idle PhysicalState.empty z.
    Proof.
      intros V Z. destruct (proj2 (proj2 guest z V)) as
        [[y [u [out [last [_ [_ [_ [E _]]]]]]]]|Q];[left|now right].
      destruct E as [[J _]|[[J _]|[[J _]|[_ J]]]];try lia;assumption.
    Qed.
  End Execution.
  Section Calls.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (pack:X->Snapshot.store->M) (unpack:M->Snapshot.store)
      (replace:M->Snapshot.store->M) (io:Peripheral.port M) (s:store) (xs:list N)
      (b:Binary.file) (is es:list extern_t) (vs:list v_ext) (u:store) (x:X).
    Local Notation prepare:=(Session.prepare h pack unpack replace s xs b is vs u x).
    Local Notation turn:=(Session.request*Closed.result M)%type.
    Inductive calls : bool -> option M -> list turn -> Prop:=
    | finish first prev :
        (first=true -> mod_start (Binary.ast b)=None) -> calls first prev []
    | launch first prev a z tail :
        Session.permitted b is es first a -> cycle io false (prepare prev a) z ->
        (tail<>[] -> Session.may_continue a (Closed.status z)) ->
        calls false (Some (Closed.state z)) tail -> calls first prev ((a,z)::tail).
    Context (imports:bool).
    Hypothesis T:Mvp.typing (Binary.ast b) is es.
    Hypothesis F:Deploy.fits imports s xs b is vs.
    Hypothesis D:Deploy.deployable imports s xs b is vs u.
    Hypothesis S:Session.available h pack unpack replace io s xs b is vs u imports.
    Local Notation pending:=(Session.pending h pack unpack replace s xs b is vs u imports x).
    Local Notation runs:=(Session.runs h pack unpack replace io s xs b is es vs u x).
    Lemma conversion first prev ts :
      calls first prev ts -> forall y st,pending prev y st -> runs first prev ts.
    Proof.
      intro C. induction C as [first prev N|first prev a z tail A V L K IH];
        intros y st I;[now constructor|].
      pose proof (Session.entry _ _ _ _ _ T A) as E.
      destruct (I _ E) as [m [U B]]. rewrite U in V.
      pose proof (proj2 S a E) as G.
      pose proof (proj1 (proj2 (guest _ _ _ _ _ _ _ y _ _ _ _ G B) z V)) as Y.
      apply Session.execute;[exact A|now rewrite U|exact L|].
      destruct (N.eq_dec (Closed.status z) 10) as [Z|Z].
      - destruct tail;[constructor;discriminate|exfalso;exact (proj1 (L ltac:(discriminate)) Z)].
      - destruct (Invocation.checked _ _ _ _ _ _ _ y _ _ _ _ _ G B Y Z)
          as [y' [st' [out [last [J [O [Q [L0 _]]]]]]]].
        apply IH with y' st'. rewrite J.
        exact (Session.reenter _ _ _ _ _ _ _ _ _ _ _ _ F D S _ _ _ _ _ E Q O L0).
    Qed.
    Theorem session ts : calls true None ts ->
      runs true None ts /\
      Session.meaning h pack unpack replace io s xs b is vs u imports x None x u ts /\
      Handoff.run Handoff.Idle (Session.schedule b ts)=
         (if Session.released b ts then Handoff.Ready else Handoff.Aborted) /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule b ts)=
         match Binary.start b with Some _=>1%nat|None=>O end.
    Proof.
      intro V. pose proof (conversion _ _ _ V x u (Session.first_call _ _ _ _ _ _ _ _ _ _ _ D x)) as R.
      split;[exact R|]. split;[exact (Session.series _ _ _ _ _ _ _ _ _ _ _ _ _ T F D S _ _ R)|].
      exact (Session.publication _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
    Qed.
  End Calls.
  Theorem publish {hf} (h:host hf) x (s:store_record (eqtype.Equality.sort hf))
      d e xs n ys loader z b is es us :
    CatalogBytes.decode n ys=Some e -> Claims.synced s d e ->
    BootLaunch.launched loader xs n ys ->
    let p:=BootLaunch.machine loader xs n ys in
    cycle (Driver.local_port p) true (image p) z ->
    Publication.verdict xs n ys z=Some (Compact.Prepared b is es us) ->
    SiliconExecution.physical /\
    exists vs,Publication.issued h s d e xs n ys b z is es us vs /\
      let u:=Publication.commit s d xs n ys z in
      forall imports (M:Type) pack unpack replace (io:Peripheral.port M) ts,
      Deploy.fits imports s xs b is vs ->
      Session.available h pack unpack replace io s xs b is vs u imports ->
      calls h pack unpack replace io s xs b is es vs u x true None ts ->
      Session.meaning h pack unpack replace io s xs b is vs u imports x None x u ts /\
      Handoff.run Handoff.Idle (Session.schedule b ts)=
         (if Session.released b ts then Handoff.Ready else Handoff.Aborted) /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule b ts)=
         match Binary.start b with Some _=>1%nat|None=>O end.
  Proof.
    intros W S L p C V. split;[exact SiliconExecution.checked|].
    pose proof (BootLaunch.ready _ _ _ _ L) as A.
    pose proof (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _ A) as R.
    pose proof (System.interpret h x s d e xs n ys W S _ _ L
      (implements _ _ _ _ (connection _ true _ R) C)) as Y.
    unfold System.answer in Y. rewrite V in Y.
    destruct Y as [vs [I _]]. exists vs. split;[exact I|].
    destruct I as [_ [E [_ U]]]. rewrite U.
    cbv zeta. intros imports M pack unpack replace io ts F G T. unfold Instantiate.built in E.
    destruct (Deploy.prepare h x imports _ _ _ _ _ _ _ _ _ _ _ _ E F)
      as [_ [Q [_ [_ [_ [_ [_ [_ D]]]]]]]].
    exact (proj2 (session _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q F D G ts T)).
  Qed.
End GuardSystem.
