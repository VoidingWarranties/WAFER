(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable tagged operations behind the pin boundary. A withheld
   ready pulse does not consult the record handler. A ready pulse
   samples exactly one completed offer when valid. *)
From WAFER Require Export StationEnd.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module StationWire.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GuardBus.reply GateDialogue.history BootRam.layout RamGuest.program
    BootRam.start PowerModel.circuit Sequential.tick.
  Inductive mode:=Load (xs:list N)|Start (g:Station.image)|Call (g:Station.image) (a:Session.request).
  Definition tag d:=match d with Load _=>0|Start _=>1|Call _ _=>2 end.
  Definition rom d:=match d with Load _=>BootRam.layout|Start g|Call g _=>Station.wiring g end.
  Definition io d:=RamPort.device (rom d).
  Definition wrap d m:=
    let b:=Station.Bank (rom d) m in
    match d with Load xs=>Station.Loading xs b|Start g=>Station.Starting g b
    | Call g a=>Station.Running g a b end.
  Definition normal e:=GuardStore.bounded e /\
    (GuardPort.ready (GuardStore.noise e)=true -> GuardStore.noise e=GuardPort.Pins true false 0).
  Definition step s k a n:=
    if GuardBus.valid a && GuardPort.ready n then
      match Station.access s k (GuardBus.header a) (GuardBus.fetch a) (GuardBus.address a) (GuardBus.write_data a) with
      | Some (t,f,w)=>Some (t,GuardPort.Pins true f w)
      | None=>None end
    else Some (s,n).
  Lemma service d m a e:normal e ->
    let n:=GuardStore.noise e in let x:=GuardStore.access (io d) a m n in
    step (wrap d m) (tag d) a n=Some (wrap d (GuardPort.state x),GuardPort.pins x).
  Proof.
    intros [_ K] n. unfold step,GuardStore.access. destruct (GuardBus.valid a && GuardPort.ready n) eqn:H;
      [|reflexivity]. apply andb_true_iff in H as [V R].
    unfold n. rewrite (K R). destruct a as [v h f p w]. cbn [GuardBus.valid] in V. subst v.
    pose proof (Station.complete (Station.Bank (rom d) m) h f p w) as T.
    cbn [Station.devices Station.cells] in T.
    destruct (Station.service _ _ _ _ _) as [[[r u] y] z] eqn:J.
    cbn [Station.devices Station.cells] in T. destruct T as [D [M [P _]]]. subst r u.
    destruct d;cbn [wrap tag Station.access N.eqb GuardBus.header GuardBus.fetch
      GuardBus.address GuardBus.write_data];rewrite J;cbv beta iota zeta;apply f_equal;
      apply (f_equal2 (@pair _ _));first [reflexivity|exact P].
  Qed.
  Fixpoint wired k q s (ds:list GuardStore.pulse) (hs:list (Processor.inputs*Peripheral.lanes)) u t c {struct ds}:=
    match ds,hs with
    | [],[]=>q=u /\ s=t /\ c=None
    | e::ds,(p,w)::hs=>
      match step s k (GuardStore.probe q e w) (GuardStore.noise e) with
      | None=>False
      | Some (v,r)=>
        let a:=GuardStore.send e w r in let y:=GuardRun.latch q a in
        p=GuardBus.reply (GuardRun.output q a) /\
        if GuardPort.halted (snd (fst w)) then
          hs=[] /\ y=u /\ v=t /\ c=Some (fst (fst w))
        else wired k y v ds hs u t c end
    | _,_=>False end.
  Lemma inject d m t:wrap d m=wrap d t <-> m=t.
  Proof.
    split;[|now intros ->]. intro H.
    pose proof (f_equal (fun s=>match s with
       | Station.Loading _ b|Station.Starting _ b|Station.Running _ _ b=>Station.cells b
       | _=>t end) H) as E. destruct d;exact E.
  Qed.
  Theorem exact d q m ds hs u t c:Forall normal ds ->
    (wired (tag d) q (wrap d m) ds hs u (wrap d t) c <->
     GuardLink.connected (io d) q m ds hs u t c).
  Proof.
    revert q m hs. induction ds as [|e ds IH];intros q m [|[p w] hs] B;
      cbn [wired GuardLink.connected].
    - rewrite inject. reflexivity.
    - reflexivity.
    - reflexivity.
    - inversion B as [|? ? N K];subst. rewrite (service d m _ e N). cbv beta iota zeta.
      destruct (GuardPort.halted _);[rewrite inject|rewrite IH by exact K];reflexivity.
  Qed.
  Definition traces d m q ds ps u t c:=
    let hs:=GateDialogue.history PowerModel.circuit (chip q) ps in
    Forall normal ds /\
    wired (tag d) (board q) (wrap d m) ds hs u (wrap d t) c.
  Lemma bounded ds:Forall normal ds -> Forall GuardStore.bounded ds.
  Proof. apply Forall_impl. intros e H. exact (proj1 H). Qed.
  Definition loading xs q ds ps u m c:=
    traces (Load xs) (BootRam.start xs 0 []) (armed q) ds ps u m c.
  Lemma cold xs q ds ps u m c:loading xs q ds ps u m c ->
    Forall GuardStore.bounded ds /\ RamRig.run xs 0 [] q ds ps u m c.
  Proof.
    intros [L W]. split;[now apply bounded|].
    exact (proj1 (exact _ _ _ _ _ _ _ _ L) W).
  Qed.
  Definition active g cmd a:=match cmd:RamTurns.command with
    | None=>Start g|Some _=>Call g a end.
  Definition previous g (prev:option IndexRam.ram):=option_map (Station.Bank (Station.wiring g)) prev.
  Lemma select g prev a:
    Station.select g (previous g prev) a=
      Station.Bank (Station.wiring g) (RamGuest.reset (Station.file g) prev a).
  Proof. destruct prev;reflexivity. Qed.
  Definition needed g (first:bool):=if first then Station.boot g else None.
  Definition permits g first prev cmd a:=
    match cmd:RamTurns.command with
    | None=>first=true /\ Station.boot g=Some a
    | Some (n,vs)=>needed g first=None /\
        Station.invoke (Station.Idle g (previous g prev)) n vs=
          Some (Station.Running g a (Station.select g (previous g prev) a))
    end.
  Lemma permitted xs first prev cmd a:
    let g:=RamTurns.image xs in
    permits g first prev cmd a <-> RamTurns.choose xs first cmd=Some a.
  Proof.
    intro g. unfold RamTurns.choose,RamTurns.mandatory. fold g.
    destruct cmd as [[n vs]|];cbn [permits needed Station.invoke].
    - unfold needed. destruct (if first then Station.boot g else None) as [v|].
      + split;[intros [F _]|intro F];discriminate.
      + destruct (Station.lookup g n vs) as [a'|].
        * split;[intros [_ J]|intro J].
          -- apply (f_equal (option_map (fun s=>match s with
               | Station.Running _ r _=>r|_=>a end))) in J.
             exact J.
          -- injection J as ->. now split.
        * split;[intros [_ F]|intro F];discriminate.
    - destruct first.
      + destruct (Station.boot g) as [v|];tauto.
      + split;[intros [F _]|intro F];discriminate.
  Qed.
  Lemma delivery xs prev cmd a ds ps u m c q:
    let g:=RamTurns.image xs in
    traces (active g cmd a) (RamGuest.reset (Station.file g) prev a)
      (BenchCalls.active q a) ds ps u m (Some c) ->
    Forall GuardStore.bounded ds /\ RamTurns.phase xs prev a q ds ps u m c.
  Proof.
    intros g [B P]. split;[now apply bounded|].
    pose proof (proj1 (exact _ _ _ _ _ _ _ _ B) P) as K.
    destruct cmd;exact K.
  Qed.
  Definition observe g cmd a c m:=
    let bank:=Station.Bank (Station.wiring g) m in
    match cmd:RamTurns.command with
    | None=>RamTurns.Reply None c None
    | Some arg=>let v:=Station.returned (Station.Running g a bank) c in
      RamTurns.Reply (Some arg) c (match v with Some (_,r)=>r|_=>None end)
    end.
  Lemma observed xs first prev cmd a c m:
    let g:=RamTurns.image xs in permits g first prev cmd a ->
    observe g cmd a c m=RamTurns.result xs cmd a c m.
  Proof.
    intros g H. destruct cmd as [z|];[reflexivity|].
    destruct H as [_ H]. unfold Station.boot,Entry.start in H.
    destruct (Binary.start _) as [[[j]]|];[|discriminate].
    injection H as <-. unfold RamTurns.result. now destruct (c=?0).
  Qed.
  Inductive calls (g:Station.image):bool->option IndexRam.ram->state->list RamTurns.reply->state->Prop:=
  | stop first prev q:needed g first=None -> calls g first prev q [] q
  | execute first prev q cmd a ds ps u m c rs last:
      permits g first prev cmd a ->
      traces (active g cmd a) (RamGuest.reset (Station.file g) prev a)
        (BenchCalls.active q a) ds ps u m (Some c) ->
      (rs<>[] -> RamTurns.usable cmd c) ->
      calls g false (Some m) (Window.advance (BenchCalls.gap q a) ps u) rs last ->
      calls g first prev q (observe g cmd a c m::rs) last.
  Theorem requests xs first prev q rs last:calls (RamTurns.image xs) first prev q rs last ->
    RamTurns.exchange xs first prev q rs last.
  Proof.
    induction 1 as [first prev q N|first prev q cmd a ds ps u m c rs last H R G _ IH].
    - constructor. exact N.
    - destruct (delivery xs prev cmd a ds ps u m c q R) as [B Y].
      rewrite (observed _ _ _ _ _ _ _ H).
      exact (RamTurns.proceed _ _ _ _ _ _ _ _ _ _ _ _ _
        (proj1 (permitted _ _ _ _ _) H) B Y G IH).
  Qed.
  Definition decide xs m:=Station.prepare (wrap (Load xs) m).
  Lemma approval xs m g:decide xs m=Some (Station.admit g) ->
    StationEnd.grant xs m=Station.Allow g.
  Proof.
    unfold decide,wrap,Station.prepare. cbn [rom]. fold (StationEnd.grant xs m).
    destruct (StationEnd.grant xs m) as [v|guest] eqn:W.
    - unfold Station.admit. destruct (Station.boot g);discriminate.
    - unfold Station.admit. destruct (Station.boot g),(Station.boot guest);
        intro J;try discriminate;
        apply (f_equal (fun w=>match w with
          | Some (Station.Starting r _,_)|Some (Station.Configured r,_)=>r|_=>g end)) in J;
        now rewrite (J:guest=g).
  Qed.
  Definition accepted xs q ds ps u m g rs last:=
    BootMemory.blob xs /\ loading xs q ds ps u m (Some 0) /\
    decide xs m=Some (Station.admit g) /\
    calls g true None (approved (Window.advance (stage q) ps u) (Station.file g)) rs last.
  Theorem session xs q ds ps u m g rs last:accepted xs q ds ps u m g rs last ->
    StationEnd.verified xs q ds (Window.advance (stage q) ps u) m g rs last.
  Proof.
    intros [X [W [D C]]].
    destruct (cold _ _ _ _ _ _ _ W) as [B R]. pose proof (approval _ _ _ D) as G.
    destruct (StationEnd.extract _ _ _ _ _ _ _ X B R G) as [-> _].
    exact (StationEnd.execute _ _ _ _ _ _ _ _ _
       (conj X (conj B (conj R (conj G (requests xs _ _ _ _ _ C)))))).
  Qed.
  Definition check xs m c:=Station.predict xs (Station.Bank BootRam.layout m) c.
  Theorem refusal xs q ds ps u m c r:BootMemory.blob xs ->
    loading xs q ds ps u m (Some c) -> check xs m c=Some (Compact.Rejected r) ->
    let v:=Window.advance (stage q) ps u in
    Station.failure (wrap (Load xs) m) c=Receipt.code r /\
    Install.rejected ClosedSource.E.host_instance empty_store_record [] Receipt.cap xs r /\
    Watchdog.blocked v.
  Proof.
    intros X W D v. destruct (cold _ _ _ _ _ _ _ W) as [B R].
    split.
    { unfold Station.failure,wrap,Station.finish. cbn [rom]. unfold check in D. now rewrite D. }
    destruct (proj2 (RamRig.candidate ClosedSource.E.host_instance tt _ _ _ _ _ _
      (BenchBoot.empty _ X)) q ds B) as [_ [_ [_ H]]].
    destruct (H _ _ _ _ R) as [A [Y _]].
    assert (K:Watchdog.decide xs 0 [] (Deadline.read xs 0 [] q ds ps)=
      Watchdog.Certified (Compact.Rejected r)).
    { rewrite <-A. unfold RamRig.decide.
      change (RamRead.decision xs 0 [] m c=Some (Compact.Rejected r)) in D. now rewrite D. }
    destruct (proj1 (Watchdog.certified _ _ _ _ _) K) as [z [E J]].
    rewrite E in K,Y. cbn [Watchdog.account] in Y. rewrite K in Y.
    destruct Y as [_ [_ [_ [V [w [t [_ [_ [P _]]]]]]]]]. exact (conj P V).
  Qed.
  Definition regular d:=forall i k,Forall normal ((d:BenchCalls.timing) i k).
  Lemma steady k:Forall normal (Bench.steady k).
  Proof.
    apply Forall_forall. intros e H. apply repeat_spec in H. subst e.
    split;[reflexivity|intro;reflexivity].
  Qed.
  Lemma prompt:regular BenchCalls.prompt.
  Proof. intros i k. apply steady. Qed.
  Lemma service_trace xs a q z prev original ds v:
    StationEnd.valid xs ->
    RamPort.both IndexRam.models prev original -> Forall normal ds ->
    play (BenchDemo.io xs) (BenchDemo.prepare xs original a) (BenchCalls.active q a) ds z v ->
    let g:=RamTurns.image xs in
    exists ps m,
      traces (active g (RamTurns.key a) a) (RamGuest.reset (Station.file g) prev a)
        (BenchCalls.active q a) ds ps (board v) m (Some (Closed.status z)) /\
      IndexRam.models m (Closed.state z) /\
      Window.advance (BenchCalls.gap q a) ps (board v)=v.
  Proof.
    intros [T [I0 _]] X B [ps [J [_ L]]] g.
    destruct (RamLink.reverse _ _ _ (RamGuest.service xs (BenchDemo.file xs)) _ _ _ _ _ _ _ J _
        (RamGuest.load xs _ _ a _ _ T I0 X)) as [t [Y R]].
    exists ps,t. split.
    - split;[exact B|]. apply (proj2 (exact _ _ _ _ _ _ _ _ B)).
      unfold active. destruct (RamTurns.key a);exact Y.
    - split;[exact R|]. destruct v as [rho f]. cbn [chip] in L. subst rho. reflexivity.
  Qed.
  Theorem reverse xs d first original ts:
    StationEnd.valid xs -> regular d ->
    BenchDemo.sequence xs first original ts ->
    forall prev q i last,RamPort.both IndexRam.models prev original ->
      BenchDemo.wires xs d i original q ts last ->
      calls (RamTurns.image xs) first prev q (map RamTurns.visible ts) last.
  Proof.
    intros V D C. induction C as [first original N|first original a z tail K E M F IH];
      intros prev q i last X W.
    - inversion W;subst. constructor. destruct first;[|reflexivity].
      apply Entry.absent. exact (N eq_refl).
    - inversion W as [|? ? ? ? ? v ? ? _ P _ Z];subst.
      destruct (service_trace xs a q z _ _ _ _ V X (D i (Closed.clocks z)) P) as [ps [m [Y [R U]]]].
      pose proof (proj2 (permitted xs first prev (RamTurns.key a) a)
        (RamTurns.picked _ _ _ (proj1 V) K)) as A.
      cbn [map]. rewrite (RamTurns.response xs (RamTurns.key a) a _ _ z eq_refl eq_refl R),
        <-(observed _ _ _ _ _ _ _ A).
      refine (execute _ _ _ _ _ _ _ _ _ _ _ _ _ A Y _ _).
      + intro B. destruct (M ltac:(intro R0;subst tail;apply B;reflexivity)) as [G H].
        unfold RamTurns.usable,RamTurns.key. destruct (Session.key a);[exact G|now apply H].
      + rewrite U. exact (IH (Some m) v (S i) last R Z).
  Qed.
  Definition exercises xs n rs:=
    forall q ds d,served (N.to_nat n) ds -> Forall normal ds ->
      BenchCalls.fair d -> regular d ->
      exists ps u m last,
        accepted xs q ds ps u m (RamTurns.image xs) rs last /\
        StationEnd.verified xs q ds (Window.advance (stage q) ps u)
          m (RamTurns.image xs) rs last /\
        exists ts,map RamTurns.visible ts=rs /\
          BenchDemo.wires xs d O None
            (approved (Window.advance (stage q) ps u) (BenchDemo.file xs)) ts last.
  Theorem build xs n ts:BenchDemo.usable xs ->
    BootReplay.delivered xs 0 [] n 1 -> BenchDemo.sequence xs true None ts ->
    exercises xs n (map RamTurns.visible ts).
  Proof.
    intros F L S0 q ds d B X H R.
    destruct (StationEnd.implement xs n ts F L S0 q ds d B H)
      as [ps [u [m [last [[Y [_ [W [G _]]]] [T V]]]]]].
    pose proof (StationEnd.extract _ _ _ _ _ _ _ Y (proj1 B) W G)
      as [_ [P [z [J _]]]].
    pose proof (StationEnd.confirmed _ _ _ _ _ J P) as K.
    exists ps,u,m,last. split;[|split;[exact V|exists ts;exact (conj eq_refl T)]].
    split;[exact Y|]. split.
    - split;[exact X|]. apply (proj2 (exact _ _ _ _ _ _ _ _ X)). exact W.
    - split.
      + unfold decide,wrap,Station.prepare. cbn [rom]. fold (StationEnd.grant xs m).
        now rewrite G.
      + exact (reverse _ _ _ _ _ K R S0 None _ _ _ I T).
  Qed.
End StationWire.
