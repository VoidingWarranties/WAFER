(* SPDX-License-Identifier: Apache-2.0 *)
(* A generation is one installation, an optional start and a sequence
   of named invocations. The physical trace specifies the memory carried
   to the next call. No intermediate Wasm stores appear in that premise. *)
From WAFER Require Export Invocation Handoff.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module Session.
  Local Open Scope N_scope.
  Record request := Request {
    key:option name;
    index:nat;
    args:list value;
    result:option value_type
  }.
  Definition permits m is es (first:bool) a :=
    Deploy.native is (index a) /\
    if first then Exports.first m es (key a) (index a) (args a) (result a)
    else match key a with
         | None=>False
         | Some k=>Exports.exposed m es k (index a) (args a) (result a) end.
  Lemma entry m is es first a : Mvp.typing m is es -> permits m is es first a ->
    Deploy.entry m is (index a) (args a) (result a).
  Proof.
    intros H [N B]. destruct first; destruct (key a) as [k|] eqn:K.
    - destruct B as [_ X]. exact (proj1 (Exports.invoke _ _ _ _ _ _ _ H X N)).
    - destruct B as [W [-> ->]]. exact (Exports.startup _ _ _ _ (proj1 H) W N).
    - exact (proj1 (Exports.invoke _ _ _ _ _ _ _ H B N)).
    - contradiction.
  Qed.
  Definition may_continue a status :=
    status<>10 /\ (key a=None -> status=0).
  Section Machine.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (pack:X->Snapshot.store->M) (unpack:M->Snapshot.store)
      (replace:M->Snapshot.store->M) (device:Peripheral.port M).
    Local Notation response:=(Closed.result M).
    Local Notation turn:=((request*response)%type).
    Context (s:store) (xs:list N) (b:Binary.file) (is es:list extern_t) (vs:list v_ext) (u:store).
    Definition machine a := Deploy.installed s xs b is vs u (index a) (args a).
    Definition address a := Deploy.target s b vs (index a).
    Definition prepare (x:X) (prev:option M) a :=
      match prev with
      | None=>pack x (image (machine a))
      | Some t=>replace t (Rearm.rearm (machine a) (unpack t) (args a)) end.
    Definition permitted first:=permits (Binary.ast b) is es first.
    Inductive runs (initial:X) : bool -> option M -> list turn -> Prop :=
    | end_of_calls first prev :
        (first=true -> mod_start (Binary.ast b)=None) ->
        runs initial first prev []
    | execute first prev a z tail :
        permitted first a ->
        Invocation.cycle device (prepare initial prev a) z ->
        (tail<>[] -> may_continue a (Closed.status z)) ->
        runs initial false (Some (Closed.state z)) tail ->
        runs initial first prev ((a,z)::tail).
    Context (imports:bool).
    Definition available :=
      (forall x m u', replace (pack x m) u'=pack x u') /\
      forall a,Deploy.entry (Binary.ast b) is (index a) (args a) (result a) ->
        Invocation.supports h pack unpack imports (machine a) (result a) device.
    Definition selected a :=
      let i:=Allocation.fresh s (Binary.ast b) vs in
      match key a with
      | None=>Instantiate.start (Binary.ast b) i=Some (address a) /\ args a=[] /\ result a=None
      | Some k=>Exports.lookup k (map (Allocation.export i) (mod_exports (Binary.ast b)))=
          Some (Exports.func (address a)) end.
    Definition ready st a m :=
      @Initial.ready hf imports (machine a) st m (args a) (address a) (result a) /\
      selected a.
    Inductive meaning (initial:X) : option M -> X -> store -> list turn -> Prop :=
    | finished prev x st : meaning initial prev x st []
    | faulty prev x st a m (z:response) :
        prepare initial prev a=pack x m -> ready st a m ->
        Closed.status z=10 -> meaning initial prev x st [(a,z)]
    | completed prev x st a m (z:response) y st' out last tail :
        prepare initial prev a=pack x m -> ready st a m -> Closed.status z<>10 ->
        Invocation.result h pack imports (machine a) (result a) device x st m
          (args a) (address a) z y st' out last ->
        meaning initial (Some (Closed.state z)) y st' tail ->
        meaning initial prev x st ((a,z)::tail).
    Hypothesis good:Mvp.typing (Binary.ast b) is es.
    Hypothesis fits:Deploy.fits imports s xs b is vs.
    Hypothesis images:Deploy.deployable imports s xs b is vs u.
    Hypothesis services:available.
    Lemma resolved first a : permitted first a -> selected a.
    Proof.
      intros H. destruct (images _ _ _ (entry _ _ _ _ _ good H)) as [J _].
      unfold selected. destruct H as [N T]. destruct (key a) as [k|] eqn:L;destruct first.
      - destruct T as [_ W]. rewrite Exports.publish,(proj2 (Exports.invoke _ _ _ _ _ _ _ good W N)).
        reflexivity.
      - rewrite Exports.publish,(proj2 (Exports.invoke _ _ _ _ _ _ _ good T N)). reflexivity.
      - destruct T as [W V]. split;[|exact V]. unfold Instantiate.start. rewrite W. exact J.
      - contradiction.
    Qed.
    Definition pending initial prev (x:X) (st:store) :=
      forall a,Deploy.entry (Binary.ast b) is (index a) (args a) (result a) ->
      exists m,prepare initial prev a=pack x m /\
        @Initial.ready hf imports (machine a) st m (args a) (address a) (result a).
    Lemma first_call initial : pending initial None initial u.
    Proof. intros a E. exists (image (machine a)). split;[reflexivity|exact (proj2 (images _ _ _ E))]. Qed.
    Lemma reenter initial a y st out :
      Deploy.entry (Binary.ast b) is (index a) (args a) (result a) ->
      @Procedures.prepared hf imports (machine a) st -> objects (machine a) st out ->
      BoundedPort.bounded out -> pending initial (Some (pack y out)) y st.
    Proof.
      intros E P Q [n [top H]] next T. exists (Rearm.rearm (machine next) out (args next)).
      destruct services as [S W]. split.
      - cbn [prepare]. rewrite (Invocation.attach _ _ _ _ _ _ _ (W a E)). apply S.
      - exact (Rearm.again _ _ _ _ _ _ _ fits images _ _ _ _ _ _ _ _ _ _ E T P Q H).
    Qed.
    Lemma continue initial first prev calls :
      runs initial first prev calls ->
      forall x st,pending initial prev x st -> meaning initial prev x st calls.
    Proof.
      intro R. induction R as [first prev F|first prev a z tail K T L R IH];
        intros x st I; [constructor|].
      pose proof (entry _ _ _ _ _ good K) as G.
      destruct (I _ G) as [m [Y V]]. rewrite Y in T.
      pose proof (resolved _ _ K) as A.
      destruct (N.eq_dec (Closed.status z) 10) as [Z0|Z0].
      - assert (tail=[]) by (destruct tail;[reflexivity|exfalso;exact (proj1 (L ltac:(discriminate)) Z0)]).
        subst tail. eapply faulty;[exact Y|now split|exact Z0].
      - destruct (Invocation.checked h pack unpack imports (machine a) _ device x _ _ _ _ z
          (proj2 services _ G) V T Z0) as [y [u' [out [last H]]]].
        eapply completed;[exact Y|now split|exact Z0|exact H|].
        apply IH. destruct H as [J [O [P [B _]]]]. rewrite J. exact (reenter initial _ _ _ _ G P O B).
    Qed.
    Theorem series initial calls :
      runs initial true None calls -> meaning initial None initial u calls.
    Proof. intro H. exact (continue _ _ _ _ H _ _ (first_call initial)). Qed.
  End Machine.
  Module H:=Handoff.
  Definition finished_event {M} (z:Closed.result M) :=
    if Closed.status z=?0 then H.Success else H.Trap.
  Definition action {M} (t:request*Closed.result M) :=
    match key (fst t) with None=>H.WithStart|Some _=>H.Launch end
      ::H.Quiet::H.Quiet::finished_event (snd t)::[].
  Definition schedule {M} b (calls:list (request*Closed.result M)) :=
    [H.Seal;H.Quiet;H.Quiet;H.Success] ++
    match Binary.start b with None=>[H.Commit]|Some _=>[] end ++ flat_map action calls.
  Definition released {M} b (calls:list (request*Closed.result M)) :=
    match Binary.start b,calls with
    | None,_=>true
    | Some _,(_,z)::_=>Closed.status z=?0
    | _,_=>false end.
  Section Control.
    Context {hf:eqtype.Equality.type} (h:host hf) {M:Type}
      (pack:eqtype.Equality.sort (host_state h)->Snapshot.store->M)
      (unpack:M->Snapshot.store) (replace:M->Snapshot.store->M) (io:Peripheral.port M)
      (s:store_record (eqtype.Equality.sort hf)) (xs:list N) (b:Binary.file) (is es:list extern_t) (vs:list v_ext)
      (u:store_record (eqtype.Equality.sort hf)) (x:eqtype.Equality.sort (host_state h)).
    Local Notation trace:=(runs h pack unpack replace io s xs b is es vs u x).
    Lemma exports_only first prev turns :
      trace first prev turns -> first=false ->
      H.run H.Ready (flat_map action turns)=H.Ready /\
        H.count H.starts H.Ready (flat_map action turns)=O.
    Proof.
      intro T. induction T as [first prev A|first prev a z tail [N P] C K R IH];intros ->;
        [now split|].
      cbn [flat_map action fst snd app]. destruct (key a) eqn:E;[|contradiction].
      unfold finished_event. destruct (Closed.status z=?0);apply IH;reflexivity.
    Qed.
    Theorem publication turns : trace true None turns ->
      let events:=schedule b turns in
      H.run H.Idle events=(if released b turns then H.Ready else H.Aborted) /\
      H.count H.starts H.Idle events=match Binary.start b with Some _=>1%nat|None=>O end.
    Proof.
      intros T. inversion T as [first prev X|first prev a z tail [N P] C K R];subst;
        unfold schedule,released.
      - specialize (X eq_refl). change (Binary.start b=None) in X. rewrite X. now split.
      - specialize (exports_only _ _ _ R eq_refl) as W.
        cbn [flat_map]. unfold action. cbn [fst snd]. unfold Exports.first in P.
        change (mod_start (Binary.ast b)) with (Binary.start b) in P.
        destruct (key a) as [k|] eqn:E.
        + destruct P as [P _]. rewrite P. unfold finished_event. destruct (Closed.status z=?0);exact W.
        + destruct P as [P _]. rewrite P. unfold finished_event.
          destruct (N.eqb_spec (Closed.status z) 0) as [Z|Z].
          * change (H.run H.Ready (flat_map action tail)=H.Ready /\
              S (H.count H.starts H.Ready (flat_map action tail))=1%nat).
            now rewrite (proj1 W),(proj2 W).
          * assert (tail=[]).
            { destruct tail;[reflexivity|exfalso;exact (Z (proj2 (K ltac:(discriminate)) E))]. }
            subst tail. now split.
    Qed.
  End Control.
  Definition mutable b is:=Materialize.mutable (tc_global (Deploy.context (Binary.ast b) is)).
  Definition closed xs b is:=Snapshot.closed xs (mutable b is).
  Definition put (_:Snapshot.store) m:Snapshot.store:=m.
  Definition attach {X} (s:X*Snapshot.store) (m:Snapshot.store):=(fst s,m).
  Definition external {X} xs b is (run:Mailbox.handler X) :=
    Mailbox.external xs (mutable b is) (BoundedPort.monitor run).
  Section Devices.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Lemma local (s:store) xs b is vs u :
      available h (Driver.attach h) id put (closed xs b is) s xs b is vs u false.
    Proof. split;[reflexivity|]. intros a E. exact (Invocation.local h (machine s xs b is vs u a) _). Qed.
    Lemma hosted (s:store) xs b is vs u run trap :
      (forall a,Deploy.entry (Binary.ast b) is (index a) (args a) (result a) ->
        External.contract h (machine s xs b is vs u a) run trap) ->
      available h Mailbox.wrap snd attach (external xs b is run) s xs b is vs u true.
    Proof.
      intro C. split; [reflexivity|]. intros a E.
      exact (Invocation.hosted _ _ _ _ _ (C a E)).
    Qed.
  End Devices.
End Session.
