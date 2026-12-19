(* SPDX-License-Identifier: Apache-2.0 *)
(* From finite runs of the guest under a record service to continuous
   powered traces, retaining all reset, launch, start and reply edges
   and the physical state passed from one invocation to the next. *)
From Sable Require Export BenchBoot.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Bench.
Module BenchCalls.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output Sequential.tick Sequential.stream
    GuardRun.restore Bench.pins Bench.tick Bench.play.
  Definition select s a:=match Session.key a with None=>s|Some _=>pause s Launch end.
  Definition gap s a:=pause (select s a) Wait.
  Definition active s a:=pause (gap s a) Wait.
  Definition interlock s a:=
    (match Session.key a with None=>True|Some _=>held s Launch end) /\
    held (select s a) Wait /\ held (gap s a) Wait /\
    GuardPhase.clean (board (active s a)) (GuardSession.engine a).
  Local Transparent Bench.pins.
  Lemma gap_ok b is es first a s:
    Session.permitted b is es first a ->
    GuardPhase.clean (board s) (GuardSession.begin_at b first) -> interlock s a.
  Proof.
    intros W Q. pose proof (GuardSession.classified _ _ _ _ _ W) as Y.
    enough (E:(match Session.key a with None=>True|Some _=>held s Launch end) /\
      GuardPhase.clean (board (select s a)) (GuardPhase.first (GuardSession.engine a))).
    { destruct E as [A G]. split;[exact A|].
      exact (GuardPhase.gap _ _ (pins (select s a) Wait) (pins (gap s a) Wait)
        (GuardSession.run a) G (awake _) (awake _)). }
    unfold GuardSession.begin_at,GuardEnd.begin_at in Q. unfold select,GuardSession.engine in *.
    destruct (Session.key a),first,(GuardEnd.starts b);try discriminate;
      first [exact (GuardPhase.launch _ (pins s Launch) Q eq_refl eq_refl)|exact (conj I Q)].
  Qed.
  Lemma request a s:
    GuardSession.request a (pins s Launch) (pins (select s a) Wait) (pins (gap s a) Wait).
  Proof. split;[apply awake|]. split;[apply awake|]. destruct (Session.key a);now repeat split. Qed.
  Lemma selected a s:board (active s a)=GuardSession.initialize a
      (board s) (pins s Launch) (pins (select s a) Wait) (pins (gap s a) Wait).
  Proof.
    unfold GuardSession.initialize,GuardSession.select,active,gap,select.
    destruct (Session.key a);reflexivity.
  Qed.
  Definition timing:=nat->nat->list GuardStore.pulse.
  Definition fair (d:timing):=forall i k,served k (d i k).
  Definition prompt:timing:=fun _=>steady.
  Lemma immediate:fair prompt.
  Proof. intros i k. apply available. Qed.
  Section Calls.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Context {Y:Type} (pack:eqtype.Equality.sort (host_state h)->Snapshot.store->Y)
      (unpack:Y->Snapshot.store) (replace:Y->Snapshot.store->Y)
      (io:Peripheral.port Y) (s:store) (xs:list N) (b:Binary.file) (is es:list extern_t)
      (vs:list v_ext) (u:store) (x:eqtype.Equality.sort (host_state h)).
    Local Notation prepare:=(Session.prepare h pack unpack replace s xs b is vs u x).
    Local Notation turn:=(Session.request*Closed.result Y)%type.
    Local Notation series:=(GuardSession.series h pack unpack replace io s xs b is es vs u x).
    Local Opaque Session.prepare Closed.run GuardSession.engine.
    Definition performs prev a (z:Closed.result Y):=
      Closed.run (Protection.limited false io) (Closed.clocks z) (prepare prev a)
        Peripheral.Idle PhysicalState.empty=Some z.
    Inductive sequence:bool->option Y->list turn->Prop:=
    | stop first prev:(first=true -> Binary.start b=None) -> sequence first prev []
    | step first prev a z tail:
        Session.permitted b is es first a -> performs prev a z ->
        (tail<>[] -> Session.may_continue a (Closed.status z)) ->
        sequence false (Some (Closed.state z)) tail -> sequence first prev ((a,z)::tail).
    Variable d:timing.
    Inductive wired: nat->option Y->state->list turn->state->Prop:=
    | quiet i prev q:wired i prev q [] q
    | execute i prev q a z v rest last:
        interlock q a ->
        play io (prepare prev a) (active q a) (d i (Closed.clocks z)) z v ->
        GuardLink.committed (GuardSession.engine a) (board v) (Closed.status z) ->
        wired (S i) (Some (Closed.state z)) v rest last ->
        wired i prev q ((a,z)::rest) last.
    Theorem physical first prev ts:sequence first prev ts -> fair d ->
      forall i q,GuardPhase.clean (board q) (GuardSession.begin_at b first) ->
      exists last,wired i prev q ts last /\ series first prev (board q) ts (board last).
    Proof.
      intro L. induction L as [first prev N|first prev a z tail K E M F IH];intros D i q Q.
      - exists q. split;constructor;exact N.
      - pose proof (gap_ok _ _ _ _ _ _ K Q) as H.
        assert (W:Closed.run (Protection.limited (Handoff.private (GuardSession.engine a)) io)
                    (Closed.clocks z) (prepare prev a) Peripheral.Idle PhysicalState.empty=Some z).
        { rewrite GuardSession.private. exact E. }
        destruct (run io _ (gap q a) _ _ _ _ (GuardSession.run a) (proj2 (proj2 (proj2 H))) W
          (D i _)) as [v [A G]].
        pose proof (Bench.physical _ _ _ _ _ _ (proj1 (D i _)) A) as T.
        change (GuardEnd.actual io (prepare prev a) (board (active q a)) (board v) z) in T.
        rewrite selected in T.
        enough (Y0:exists last,wired (S i) (Some (Closed.state z)) v tail last /\
          series false (Some (Closed.state z)) (board v) tail (board last)).
        { destruct Y0 as [last [C B]]. exists last. split.
          - exact (execute _ _ _ _ _ _ _ _ H A G C).
          - eapply GuardSession.invoke;[exact K|exact (request a q)|exact T|exact M|exact B]. }
        destruct tail as [|r tail].
        + exists v. split;constructor;discriminate.
        + pose proof (proj1 G) as P. rewrite (GuardSession.resume _ _ (M ltac:(discriminate))) in P.
          exact (IH D (S i) v P).
    Qed.
  End Calls.
  Section Handoff.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Context (s:store) (d:Catalog.directory) (e:Claims.env) (xs:list N) (n:N)
      (ys:list N) (k:N) (b:Binary.file) (is es:list extern_t) (us:list Claims.slot)
      (a:state) (ds:list GuardStore.pulse) (z:Closed.result Snapshot.store) (v:state)
      (vs:list v_ext).
    Local Notation u:=(Instantiate.after s (Binary.ast b) vs).
    Context {Y:Type} (pack:eqtype.Equality.sort (host_state h)->Snapshot.store->Y)
      (unpack:Y->Snapshot.store) (replace:Y->Snapshot.store->Y)
      (io:Peripheral.port Y) (imports:bool).
    Local Opaque Instantiate.after BootSeed.file BootLaunch.machine GuardRun.latch Publication.verdict.
    Theorem continue:
      BenchBoot.issued h s d e xs n ys k b is es us a ds z v vs ->
      Deploy.fits imports s xs b is vs ->
      Session.available h pack unpack replace io s xs b is vs u imports ->
      forall ts,sequence h pack unpack replace io s xs b is es vs u x true None ts ->
      forall delay,fair delay -> exists last,
        wired h pack unpack replace io s xs b is vs u x delay O None (approved v b) ts last /\
        Session.meaning h pack unpack replace io s xs b is vs u imports x None x u ts /\
        Handoff.count Handoff.starts Handoff.Idle (Session.schedule b ts)=
          match Binary.start b with Some _=>1%nat|None=>O end /\
        published last (Session.released b ts).
    Proof.
      intros [_ [_ [[_ [K _]] [_ C]]]] F A ts S0 delay Q.
      destruct (physical _ _ _ _ _ _ _ _ _ _ _ _ _ delay _ _ _ S0 Q O (approved v b) C)
        as [last [V W]]. exists last. split;[exact V|].
      unfold Instantiate.built in K.
      destruct (Deploy.prepare h x imports _ _ _ _ _ _ _ _ _ _ _ _ K F)
        as [_ [P [_ [_ [_ [_ [_ [_ D]]]]]]]].
      destruct (GuardSession.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ P F D A _ _ _ C W)
        as [M [G E]]. split;[exact M|]. split;[exact G|].
      intros j L. exact (GuardSession.published _ _ _ E L).
    Qed.
  End Handoff.
End BenchCalls.
