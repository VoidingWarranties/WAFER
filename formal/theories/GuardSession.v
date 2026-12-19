(* SPDX-License-Identifier: Apache-2.0 *)
(* Carry physical latch values all the way from successful boot,
   through the optional start, to repeated export invocations.
   The backend selects entries and signals staging completion. *)
From Sable Require Export GuardEnd.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module GuardSession.
  Local Open Scope N_scope.
  Local Opaque GuardEnd.actual GuardRun.latch GuardRun.restore BootLaunch.machine Deploy.installed.
  Definition begin_at b (first:bool):=if first then GuardEnd.begin_at b else Handoff.Ready.
  Definition prior b first:=if first && GuardEnd.starts b then Handoff.Prepare else Handoff.Ready.
  Definition engine a:=match Session.key a with None=>Handoff.Start|Some _=>Handoff.Call end.
  Definition select a q l:=match Session.key a with None=>q|Some _=>GuardRun.latch q l end.
  Definition initialize a q l u v:=GuardRun.latch (GuardRun.latch (select a q l) u) v.
  Definition request a l u v:=
    GuardPhase.ready u /\ GuardPhase.ready v /\
    (match Session.key a with
     | Some _=>GuardPhase.ready l /\ GuardMode.launch (GuardRun.read l)=true
     | None=>True end).
  Lemma run a:GuardPhase.executing (engine a)=true.
  Proof. unfold engine. destruct (Session.key a);reflexivity. Qed.
  Lemma private a:Handoff.private (engine a)=false.
  Proof. unfold engine. destruct (Session.key a);reflexivity. Qed.
  Lemma classified b is es first a:Session.permitted b is es first a ->
    (if first && GuardEnd.starts b then engine a=Handoff.Start else engine a=Handoff.Call).
  Proof.
    intros [_ K]. unfold engine,GuardEnd.starts. destruct first;destruct (Session.key a) eqn:L;
      cbn [andb];try contradiction;try reflexivity.
    all:destruct K as [W _];change (mod_start (Binary.ast b)) with (Binary.start b) in W;
      rewrite W;reflexivity.
  Qed.
  Lemma launch b is es first a q l u v:Session.permitted b is es first a ->
    GuardPhase.clean q (begin_at b first) -> request a l u v ->
    GuardPhase.clean (initialize a q l u v) (engine a).
  Proof.
    intros W D [U0 [V C]].
    assert (K:GuardPhase.clean (select a q l) (GuardPhase.first (engine a))).
    { pose proof (classified b is es first a W) as Y.
      unfold begin_at,GuardEnd.begin_at in D. unfold select,engine in *.
      destruct (Session.key a),first,(GuardEnd.starts b);try discriminate;
        try exact D;exact (proj2 (GuardPhase.launch _ _ D (proj1 C) (proj2 C))). }
    exact (proj2 (proj2 (GuardPhase.gap _ _ _ _ (run a) K U0 V))).
  Qed.
  Lemma schedule {Y} b is es first a (z:Closed.result Y):
    Session.permitted b is es first a ->
    Handoff.run (prior b first) (Session.action (a,z))=Handoff.next (engine a) (GuardPhase.exit (Closed.status z)).
  Proof.
    intros W. pose proof (classified b is es first a W) as K.
    unfold prior,engine,Session.action,Session.finished_event in *. cbn [fst snd].
    destruct (Session.key a),(first && GuardEnd.starts b);try discriminate;reflexivity.
  Qed.
  Lemma resume a code: Session.may_continue a code ->
    Handoff.next (engine a) (GuardPhase.exit code)=Handoff.Ready.
  Proof.
    intros [_ K]. unfold engine,GuardPhase.exit. destruct (Session.key a).
    - destruct (code=?0);reflexivity.
    - rewrite (K eq_refl). reflexivity.
  Qed.
  Lemma append t xs ys:Handoff.run t (xs++ys)=Handoff.run (Handoff.run t xs) ys.
  Proof. revert t. induction xs;intros t;[reflexivity|apply IHxs]. Qed.
  Section Invocations.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Context {Y:Type} (pack:eqtype.Equality.sort (host_state h)->Snapshot.store->Y)
      (unpack:Y->Snapshot.store) (replace:Y->Snapshot.store->Y)
      (io:Peripheral.port Y) (s:store) (xs:list N) (b:Binary.file) (is es:list extern_t)
      (vs:list v_ext) (u:store) (x:eqtype.Equality.sort (host_state h)).
    Local Notation prepare:=(Session.prepare h pack unpack replace s xs b is vs u x).
    Local Notation turn:=(Session.request*Closed.result Y)%type.
    Inductive series:bool->option Y->BitNet.frame->list turn->BitNet.frame->Prop:=
    | stop first prev q:(first=true -> Binary.start b=None) -> series first prev q [] q
    | invoke first prev q a l g k y z rest last:
        Session.permitted b is es first a -> request a l g k ->
        GuardEnd.actual io (prepare prev a) (initialize a q l g k) y z ->
        (rest<>[] -> Session.may_continue a (Closed.status z)) ->
        series false (Some (Closed.state z)) y rest last ->
        series first prev q ((a,z)::rest) last.
    Variable imports:bool.
    Hypothesis W:Mvp.typing (Binary.ast b) is es.
    Hypothesis F0:Deploy.fits imports s xs b is vs.
    Hypothesis D:Deploy.deployable imports s xs b is vs u.
    Hypothesis V:Session.available h pack unpack replace io s xs b is vs u imports.
    Local Notation pending:=(Session.pending h pack unpack replace s xs b is vs u imports x).
    Local Notation calls:=(GuardSystem.calls h pack unpack replace io s xs b is es vs u x).
    Theorem link first prev q ts last:series first prev q ts last ->
      GuardPhase.clean q (begin_at b first) -> forall host0 st,pending prev host0 st ->
      calls first prev ts /\
        GuardPhase.clean last (Handoff.run (prior b first) (flat_map Session.action ts)).
    Proof.
      intro R0. induction R0 as [first prev q N|first prev q a l g k y z rest last
        K L0 C G T0 IH];intros Q host0 st I.
      - split;[now constructor|].
        unfold prior,begin_at,GuardEnd.begin_at,GuardEnd.starts in *.
        destruct first;[rewrite (N eq_refl) in *|];exact Q.
      - pose proof (Session.entry _ _ _ _ _ W K) as E0.
        destruct (I a E0) as [m [J0 A0]]. rewrite J0 in C.
        pose proof (proj2 V a E0) as B0.
        pose proof (GuardSystem.productive h pack unpack _ _ _ _ host0 _ _ _ _ B0 A0) as P0.
        destruct (GuardEnd.finish _ _ _ _ (run a) (launch _ _ _ _ _ _ _ _ _ K Q L0) P0 _ _ C)
          as [I0 [D0 _]].
        rewrite (private a) in I0.
        cbn [flat_map]. rewrite append,(schedule b is es first a z K).
        destruct rest as [|r rest].
        + inversion T0;subst. split;[|exact D0].
          apply GuardSystem.launch;[exact K|now rewrite J0|exact G|constructor;discriminate].
        + pose proof (G ltac:(discriminate)) as N. rewrite (resume _ _ N) in D0 |- *.
          pose proof (GuardSystem.implements _ _ _ _ (GuardSystem.connection _ false _ P0) I0) as E.
          destruct (Invocation.checked h pack unpack _ _ _ _ host0 _ _ _ _ _ B0 A0 E (proj1 N))
            as [host1 [st' [out [end0 [Y0 [O [P0' [B1 _]]]]]]]].
          rewrite Y0 in IH.
          destruct (IH D0 _ _ (Session.reenter _ _ _ _ _ _ _ _ _ _ _ _ F0 D V _ _ _ _ _ E0 P0' O B1))
            as [J1 T1].
          split;[|exact T1]. apply GuardSystem.launch;[exact K|now rewrite J0|exact G|now rewrite Y0].
    Qed.
    Theorem checked q ts last:GuardPhase.clean q (GuardEnd.begin_at b) ->
      series true None q ts last ->
      Session.meaning h pack unpack replace io s xs b is vs u imports x None x u ts /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule b ts)=
        match Binary.start b with Some _=>1%nat|None=>O end /\
      GuardPhase.clean last (if Session.released b ts then Handoff.Ready else Handoff.Aborted).
    Proof.
      intros E0 C.
      destruct (link _ _ _ _ _ C E0 x u
        (Session.first_call _ _ _ _ _ _ _ _ _ _ _ D x)) as [R0 K].
      destruct (GuardSystem.session _ _ _ _ _ _ _ _ _ _ _ _ _ _ W F0 D V _ R0)
        as [_ [Y0 [T0 G]]].
      split;[exact Y0|]. split;[exact G|]. rewrite <-T0.
      unfold prior,GuardEnd.starts in K. unfold Session.schedule.
      destruct (Binary.start b);exact K.
    Qed.
  End Invocations.
  Lemma published q ok p:
    GuardPhase.clean q (if ok:bool then Handoff.Ready else Handoff.Aborted) -> GuardPhase.ready p ->
    nth 14 (GuardRun.output q p) false=ok /\ nth 16 (GuardRun.output q p) false=negb ok.
  Proof.
    intros [_ [D _]] K. rewrite GuardRun.visible.
    destruct (GuardRun.status (GuardRun.restore q) (GuardRun.read p)) as [_ [W [C _]]].
    rewrite W,C. unfold GuardMode.in_phase in D. unfold GuardMode.published,GuardMode.aborted.
    unfold GuardPhase.ready in K. rewrite D,K,(proj1 (proj1 (andb_true_iff _ _) K)).
    destruct ok;now split.
  Qed.
  Theorem publish {hf} (h:host hf) x (s:store_record (eqtype.Equality.sort hf))
      d e xs n ys loader q w z b is es us a:
    CatalogBytes.decode n ys=Some e -> Claims.synced s d e ->
    BootLaunch.launched loader xs n ys -> GuardPhase.clean q Handoff.Boot ->
    let p:=BootLaunch.machine loader xs n ys in
    GuardEnd.actual (Driver.local_port p) (image p) q w z ->
    Publication.verdict xs n ys z=Some (Compact.Prepared b is es us) ->
    GuardEnd.authorized b a ->
    GuardEnd.physical /\ GuardPhase.held w a /\
    exists vs,Publication.issued h s d e xs n ys b z is es us vs /\
      let u:=Publication.commit s d xs n ys z in
      forall imports (Y:Type) pack unpack replace (io:Peripheral.port Y) ts last,
      Deploy.fits imports s xs b is vs ->
      Session.available h pack unpack replace io s xs b is vs u imports ->
      series h pack unpack replace io s xs b is es vs u x true None (GuardRun.latch w a) ts last ->
      Session.meaning h pack unpack replace io s xs b is vs u imports x None x u ts /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule b ts)=
        match Binary.start b with Some _=>1%nat|None=>O end /\
      forall j,GuardPhase.ready j ->
        nth 14 (GuardRun.output last j) false=Session.released b ts /\
        nth 16 (GuardRun.output last j) false=negb (Session.released b ts).
  Proof.
    intros W S0 D Q p C V P0. pose proof (BootLaunch.ready _ _ _ _ D) as A0.
    pose proof (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _ A0) as B0.
    destruct (GuardEnd.finish _ _ _ Handoff.Boot eq_refl Q B0 _ _ C) as [T0 K].
    destruct (GuardEnd.accept _ _ _ _ _ _ _ _ _ _ _ W V K P0) as [Y0 Y1].
    split;[exact GuardEnd.exact|]. split;[exact Y0|].
    destruct (GuardSystem.publish h x s d e xs n ys loader z b is es us W S0 D T0 V)
      as [_ [vs [I _]]]. exists vs. split;[exact I|].
    destruct I as [_ [R0 [_ G]]]. rewrite G.
    cbv zeta. intros imports Y pack unpack replace io ts last F0 L0 C0. unfold Instantiate.built in R0.
    destruct (Deploy.prepare h x imports _ _ _ _ _ _ _ _ _ _ _ _ R0 F0)
      as [_ [E0 [_ [_ [_ [_ [_ [_ D0]]]]]]]].
    destruct (checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0 F0 D0 L0 _ _ _ Y1 C0) as [O [N H0]].
    split;[exact O|]. split;[exact N|]. intros j J0. exact (published _ _ _ H0 J0).
  Qed.
End GuardSession.
