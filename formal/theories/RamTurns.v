(* SPDX-License-Identifier: Apache-2.0 *)
(* Recover active cycles, transactions and the value observed on a raw
   completion directly from the store/gate interaction. *)
From WAFER Require Export Station BenchMeaning Window.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module RamTurns.
  Local Open Scope N_scope.
  Local Opaque GuardStore.back GuardStore.store GuardStore.update GuardEvents.events
    GuardEvents.wait PowerModel.circuit Sequential.tick GuardRun.latch
    GateDialogue.history GuardRun.restore Bench.pins.
  Theorem trace {A} (io:Peripheral.port A) q m ds hs u out c:
    GuardLink.connected io q m ds hs u out (Some c) ->
    exists z,GuardEvents.trace io q m ds hs=Some z /\ Closed.status z=c /\ Closed.state z=out.
  Proof.
    revert q m hs. induction ds as [|d ds IH];intros q m [|[p w] hs];cbn [GuardLink.connected];
      try contradiction;[intros [_ [_ F]];discriminate|].
    cbn [GuardEvents.trace]. intros [_ T]. destruct (GuardPort.halted _).
    - destruct T as [-> [_ [<- H]]]. injection H as ->. eexists. now repeat split.
    - destruct (IH _ _ _ T) as [z [G [V E]]]. rewrite G. destruct (GuardEvents.wait _ _ _);
        eexists;split;[reflexivity| |reflexivity|];exact (conj V E).
  Qed.
  Local Notation b:=(BenchDemo.file).
  Local Notation r:=IndexRam.ram.
  Local Notation y:=Snapshot.store.
  Local Notation turn:=(Session.request*Closed.result y)%type.
  Definition phase xs prev a q ds ps u m c:=
    let dev:=RamGuest.device xs (b xs) in
    let start:=RamGuest.reset (b xs) prev a in
    GuardLink.connected dev (board (BenchCalls.active q a)) start ds
      (GateDialogue.history PowerModel.circuit (chip (BenchCalls.active q a)) ps) u m (Some c).
  Theorem decode xs prev a q ds ps u m c original:
    Mvp.typing (Binary.ast (b xs)) [] (BenchDemo.exports xs) ->
    SparseGuest.initialized (Binary.ast (b xs)) ->
    RamPort.both IndexRam.models prev original ->
    phase xs prev a q ds ps u m c ->
    exists z,let end_state:=Window.advance (BenchCalls.gap q a) ps u in
      play (BenchDemo.io xs) (BenchDemo.prepare xs original a) (BenchCalls.active q a) ds z end_state /\
      Closed.status z=c /\ IndexRam.models m (Closed.state z).
  Proof.
    intros T V B H.
    destruct (RamLink.forward _ _ _ (RamGuest.service xs (b xs)) _ _ _ _ _ _ _ H _
      (RamGuest.load xs _ _ a _ _ T V B)) as [t [J K]].
    destruct (trace _ _ _ _ _ _ _ _ J) as [z [A [E D]]]. subst t. rewrite <-E in J.
    exists z. split;[exists ps;exact (conj J (conj A eq_refl))|exact (conj E K)].
  Qed.
  Local Notation h:=ClosedSource.E.host_instance.
  Local Notation seed:=empty_store_record.
  Definition command:=option (list N*list N).
  Record reply:=Reply {requested:command; status:N; returned:option N}.
  Definition key (a:Session.request):command:=
    option_map (fun k=>(map Byte.to_N k,map Linear.raw (Session.args a))) (Session.key a).
  Definition visible (t:turn):=
    let a:=fst t in let z:=snd t in let c:=Closed.status z in
    Reply (key a) c (if c=?0 then
      match Session.result a with None=>None|Some _=>Some (Snapshot.data (Closed.state z) 2 0) end
      else None).
  Definition image xs:=Station.configure xs (b xs) (BenchDemo.exports xs).
  Definition mandatory xs (first:bool):=if first then Station.boot (image xs) else None.
  Definition choose xs first cmd:=
    match mandatory xs first,cmd with
    | Some a,None=>Some a
    | None,Some (k,vs)=>Station.lookup (image xs) k vs
    | _,_=>None end.
  Lemma optional xs first:mandatory xs first=None -> first=true -> Binary.start (b xs)=None.
  Proof. intros E ->. exact (proj1 (Entry.absent _) E). Qed.
  Lemma allowed xs first cmd a:choose xs first cmd=Some a ->
    Session.permitted (b xs) [] (BenchDemo.exports xs) first a /\ key a=cmd.
  Proof.
    unfold choose. destruct (mandatory xs first) as [v|] eqn:E;intros H;
      destruct cmd as [[k vs]|];try discriminate.
    - injection H as ->. destruct first;[|discriminate].
      destruct (Entry.begin_at _ (BenchDemo.exports xs) _ E) as [K F0].
      split;[exact K|]. unfold key. now rewrite F0.
    - destruct (Entry.authorized (b xs) (BenchDemo.exports xs) k vs _ first
        ltac:(intros ->;exact E) H) as [P [n [K [W J]]]].
      split;[exact P|]. unfold key. now rewrite K;cbn [option_map];rewrite W,J.
  Qed.
  Definition result xs cmd a c m:=
    Reply cmd c (if c=?0 then Station.result a (Station.Bank (Station.wiring (image xs)) m) else None).
  Definition usable cmd c:=
    match cmd:command with None=>c=0|_=>c<>10 end.
  Inductive exchange (xs:list N):bool->option r->state->list reply->state->Prop:=
    | conclude first prev q:mandatory xs first=None -> exchange xs first prev q [] q
    | proceed first prev q cmd a ds ps u m c rs end_state:
       choose xs first cmd=Some a ->
       Forall GuardStore.bounded ds ->
       phase xs prev a q ds ps u m c ->
       (rs<>[] -> usable cmd c) ->
       exchange xs false (Some m) (Window.advance (BenchCalls.gap q a) ps u) rs end_state ->
       exchange xs first prev q (result xs cmd a c m::rs) end_state.
  Lemma response xs cmd a c m z:key a=cmd -> Closed.status z=c ->
    IndexRam.models m (Closed.state z) -> visible (a,z)=result xs cmd a c m.
  Proof.
    intros <- <- D. unfold visible,result,Station.result. cbn [fst snd Station.cells].
    now rewrite (IndexRam.byte _ _ 2 0 D).
  Qed.
  Definition series xs:=GuardSession.series h (Driver.attach h) id Session.put (BenchDemo.io xs)
    seed xs (b xs) [] (BenchDemo.exports xs) [] (BenchDemo.init xs) tt.
  Lemma again cmd a c:key a=cmd -> usable cmd c -> Session.may_continue a c.
  Proof.
    intros <-. unfold usable,key,Session.may_continue. destruct (Session.key a);cbn [option_map].
    - split;[assumption|discriminate].
    - intro. split;[lia|auto].
  Qed.
  Theorem history xs first prev q rs last:
    Mvp.typing (Binary.ast (b xs)) [] (BenchDemo.exports xs) ->
    SparseGuest.initialized (Binary.ast (b xs)) ->
    exchange xs first prev q rs last ->
    forall original,RamPort.both IndexRam.models prev original ->
      exists ts,series xs first original (board q) ts (board last) /\ map visible ts=rs.
  Proof.
    intros T V C. induction C as [first prev q F|first prev q cmd a ds ps u m c rs last
                                  J L R G K IH];intros original B.
    - exists []. split;[constructor;exact (optional _ _ F)|reflexivity].
    - destruct (decode _ _ _ _ _ _ _ _ _ _ T V B R) as [z [P [E A]]].
      destruct (IH (Some (Closed.state z)) A) as [ts [Y <-]].
      destruct (allowed _ _ _ _ J) as [Q N].
      exists ((a,z)::ts). split;[|cbn [map];now rewrite (response xs _ _ _ _ _ N E A)].
      pose proof (physical _ _ _ _ _ _ L P) as S0.
      change (GuardEnd.actual (BenchDemo.io xs) (BenchDemo.prepare xs original a)
        (board (BenchCalls.active q a)) u z) in S0.
      rewrite BenchCalls.selected in S0.
      eapply GuardSession.invoke;[exact Q|exact (BenchCalls.request a q)|exact S0| |exact Y].
      intros H. rewrite E. apply (again _ _ _ N). apply G. now destruct ts.
  Qed.
  Lemma picked xs first a:
    Mvp.typing (Binary.ast (b xs)) [] (BenchDemo.exports xs) ->
    Session.permitted (b xs) [] (BenchDemo.exports xs) first a ->
    choose xs first (key a)=Some a.
  Proof.
    destruct a as [[k|] j vs r0];unfold Session.permitted,Session.permits,choose,key,mandatory,
      Station.boot,Station.lookup,image;
      cbn [Station.configure Station.file Station.exports Session.key Session.index Session.args
          Session.result option_map];intros T [_ E];destruct first;cbn [Exports.first] in E.
    - destruct E as [A X]. rewrite (proj2 (Entry.absent _) A). exact (Entry.exposed _ _ _ _ _ _ T X).
    - exact (Entry.exposed _ _ _ _ _ _ T E).
    - destruct E as [A [-> ->]]. change (Binary.start (b xs)=Some (Exports.starts j)) in A.
      unfold Entry.start. now rewrite A.
    - contradiction.
  Qed.
  Theorem implement xs d first original ts:
    Mvp.typing (Binary.ast (b xs)) [] (BenchDemo.exports xs) ->
    SparseGuest.initialized (Binary.ast (b xs)) ->
    BenchCalls.fair d ->
    BenchDemo.sequence xs first original ts ->
    forall prev q i, RamPort.both IndexRam.models prev original ->
      GuardPhase.clean (board q) (GuardSession.begin_at (b xs) first) ->
      exists last,exchange xs first prev q (map visible ts) last /\
        BenchDemo.wires xs d i original q ts last.
  Proof.
    intros T V D C. induction C as [first original N|first original a z tail K E M F IH];
      intros prev q i X Q.
    - exists q. split;[apply conclude|constructor]. destruct first;[|reflexivity].
      apply Entry.absent. exact (N eq_refl).
    - pose proof (BenchCalls.gap_ok _ _ _ _ _ _ K Q) as H.
      assert (W:Closed.run (Protection.limited (Handoff.private (GuardSession.engine a)) (BenchDemo.io xs))
                    (Closed.clocks z) (BenchDemo.prepare xs original a) Peripheral.Idle PhysicalState.empty=Some z).
      { rewrite GuardSession.private. exact E. }
      destruct (Bench.run _ _ (BenchCalls.gap q a) _ _ _ _ (GuardSession.run a)
        (proj2 (proj2 (proj2 H))) W (D i _)) as [v [A G]].
      destruct A as [ps [J [P L]]].
      destruct (RamLink.reverse _ _ _ (RamGuest.service xs (b xs)) _ _ _ _ _ _ _ J _
        (RamGuest.load xs _ _ a _ _ T V X)) as [t [Y R]].
      assert (U:Window.advance (BenchCalls.gap q a) ps (board v)=v).
      { destruct v as [rho f]. cbn [chip] in L. subst rho. reflexivity. }
      assert (Z:exists last,exchange xs false (Some t) v (map visible tail) last /\
        BenchDemo.wires xs d (S i) (Some (Closed.state z)) v tail last).
      { destruct tail as [|x tail].
        - exists v. split;constructor. reflexivity.
        - pose proof (proj1 G) as B. rewrite (GuardSession.resume _ _ (M ltac:(discriminate))) in B.
          exact (IH (Some t) v (S i) R B). }
      destruct Z as [last [O Z]]. exists last. split.
      + cbn [map]. rewrite (response xs (key a) a _ _ z eq_refl eq_refl R).
        refine (proceed xs first prev q (key a) a (d i (Closed.clocks z)) ps (board v) t (Closed.status z)
           (map visible tail) last (picked _ _ _ T K) (proj1 (D i (Closed.clocks z))) Y _ _).
        2: { rewrite U. exact O. }
        intro B. destruct (M ltac:(intro R0;subst tail;apply B;reflexivity)) as [N F0].
        unfold usable,key. destruct (Session.key a) eqn:K0;[exact N|now apply F0].
      + refine (BenchCalls.execute h (Driver.attach h) id Session.put (BenchDemo.io xs) seed xs (b xs) [] []
          (BenchDemo.init xs) tt d i original q a z v tail last H _ G Z).
        exists ps. exact (conj J (conj P L)).
  Qed.
End RamTurns.
