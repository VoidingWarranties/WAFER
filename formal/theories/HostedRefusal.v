(* SPDX-License-Identifier: Apache-2.0 *)
(* The same binary that succeeds with the echo service now has a trapping imported start. The guard aborts the generation and never publishes it. *)
From Sable Require Export HostedDemo.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedRefusal.
  Local Open Scope N_scope.
  Import HostModule TreeBench.
  Local Notation hf:=EchoHost.hf.
  Local Notation X:=EchoHost.calls.
  Definition reject:host hf.
  Proof.
    refine (@Build_host hf EchoHost.history
      (fun x s t fn vs y z=>y=x /\ z=Some (s,result_trap)) _ _ _).
    - intros x t s f vs y u r [_ E]. injection E as -> ->. apply properties.store_extension_same.
    - intros x t s f vs y u r [_ E]. injection E as -> ->. trivial.
    - intros x ps rs s f vs y u r _ [_ E]. injection E as -> ->. reflexivity.
  Defined.
  Definition disabled:Mailbox.handler X:=fun _ _ _ _ _=>None.
  Definition reports:External.reports X:=fun _ _ _ _ _=>true.
  Local Notation view:=HostedDemo.view.
  Local Notation io g:=(HostedGuard.device (view g) reject disabled).
  Local Notation load g:=(HostedGuard.prepare (view g) reject []).
  Local Notation seqs g:=(HostedCalls.sequence (view g) reject disabled []).
  Definition entry:=Session.Request None O [] None.
  Theorem contract g:HostedGuard.service (view g) reject disabled reports.
  Proof. intros a V x m s i fp args addr r fn A B C D E F. now split. Qed.
  Lemma remains:HostedGuard.remains disabled.
  Proof. intros x m i l k y s v A B. discriminate. Qed.
  (* Compute just the selected closure. The abstract Wasm store can
     contain four GiB of memory and a table near the index limit. *)
  Definition host_entry g:=
    match nth_error (HostImage.functions (pool g) (ast g) (bindings g))
        (nth O (inst_funcs (instance g)) O) with
    | Some (FC_func_host _ _)=>true
    | _=>false end.
  Definition probe e:=
    match EchoProof.choose e with
    | Some (g,_)=>
        match Binary.start (file g) with
        | Some (Build_module_start (Mk_funcidx O))=>host_entry g
        | _=>false end
    | _=>false end.
  Lemma measured:probe EchoEdges.hosted=true.
  Proof. vm_compute. reflexivity. Qed.
  Local Opaque Closed.run Session.prepare TreeGuardRun.output GateDialogue.history
    Instantiate.after HostPool.state.
  Lemma direct g m:HostModule.ready g -> host_entry g=true ->
    ~HostedState.root (view g) entry (final g) m.
  Proof.
    intros R T [_ _ _ [idx [count [n [top [ts [es [_ [_ F]]]]]]]]].
    pose proof (proj1 (HostImage.labels _ _ _ (initialized _ R))) as L.
    change (s_funcs (final g)=HostImage.functions (pool g) (ast g) (bindings g)) in L.
    assert (Y:HostedEntry.addr (view g) entry=nth O (inst_funcs (instance g)) O).
    { unfold instance. rewrite HostPatch.fresh. reflexivity. }
    unfold host_entry in T. rewrite L,Y in F.
    refine (eq_ind_r (fun v=>match v with Some (FC_func_host _ _)=>true | _=>false end=true -> False) _ F T).
    discriminate.
  Qed.
  Definition response g z:=
    Closed.status z=10 /\ Closed.clocks z=72%nat /\
    seqs g true None [(entry,z)] /\ Session.released (file g) [(entry,z)]=false.
  Lemma failed g:HostModule.ready g -> Binary.start (file g)=Some (Exports.starts O) ->
    host_entry g=true -> exists z,response g z.
  Proof.
    intros R S T. pose proof (HostedDemo.active g R) as A.
    assert (K:HostedEntry.accept (view g) true entry)
      by (split;[exact (le_n O)|exact (conj S (conj eq_refl eq_refl))]).
    pose proof (proj1 (HostedEntry.resolved _ _ _ A K)) as V.
    pose proof (HostedState.first _ _ A V) as I.
    set (p:=HostedEntry.cpu (view g) entry) in *.
    set (m:=World.image p) in *.
    assert (J:load g None entry=([],m)) by (unfold m,p;reflexivity).
    destruct (HostedState.dispatch _ _ _ _ A V I) as [F|[fn [d [_ D]]]].
    { exact (False_rect _ (direct g m R T F)). }
    destruct (HostedState.header _ _ _ _ I) as [cnt [n [top H]]].
    destruct (Launch.entry (rom p) (mut p) _ _ _ _ _ H)
      as [c [P [O0 [B [X0 [[C _] _]]]]]].
    destruct (HostedClock.refusal p (BoundedPort.monitor disabled) [] m entry c d
      P O0 B C X0 D eq_refl) as [es [E _]].
    pose proof (HostedTrace.pending (view g) reject [] A None [] _ entry m
      (HostedTrace.start (view g) reject [] A) V J I) as G.
    pose proof (GuestAccess.runs _ _ (HostedGuard.discipline (view g) reject disabled A remains)
      72 ([],m) Peripheral.Idle PhysicalState.empty G Logic.I HeadShape.reset) as W.
    exists (Closed.Result ([],FrameClock.make m c d) 10 es 72).
    split;[reflexivity|]. split;[reflexivity|]. split.
    - econstructor.
      + exact K.
      + unfold TreeBenchCalls.performs.
        change (Closed.run (Protection.limited false (io g)) 72 (load g None entry)
          Peripheral.Idle PhysicalState.empty=Some (Closed.Result ([],FrameClock.make m c d) 10 es 72)).
        rewrite J,W. exact E.
      + intro Q. contradiction.
      + constructor. discriminate.
    - unfold Session.released. rewrite S. reflexivity.
  Qed.
  Lemma stopped e:probe e=true -> exists g us z,EchoProof.input e g us /\ response g z.
  Proof.
    intro W. unfold probe in W.
    destruct (EchoProof.choose _) as [[g us]|] eqn:Y;[|discriminate].
    destruct (Binary.start _) as [[[j]]|] eqn:S;[|discriminate]. destruct j;[|discriminate].
    pose proof (EchoProof.selected _ _ _ Y) as R.
    destruct (failed _ (proj1 R) S W) as [z H]. now exists g,us,z.
  Qed.
  Definition aborts g z:=forall b R,RouteScene.read b -> Connectivity.interpretation R ->
    forall q0 l0 q,Panel.physical b R q0 l0 q ->
    TreeGuardPhase.clean (board q) (TreeGuardEnd.begin_at (file g)) ->
    forall d,TreeBenchCalls.fair d ->
    exists last l,Panel.physical b R q0 (Panel.plus l0 l) last /\
      HostedPanel.result (view g) reject disabled [] [(entry,z)] last /\ published last false.
  Theorem trapping_start:exists g us z,
    EchoProof.input EchoEdges.hosted g us /\ response g z /\ aborts g z.
  Proof.
    destruct (stopped _ measured) as [g [us [z [P Y]]]]. exists g,us,z.
    split;[exact P|]. split;[exact Y|].
    destruct Y as [_ [_ [V E]]]. intros b R B H q0 l0 q D Q d F.
    pose proof (HostedDemo.active g (proj1 P)) as A.
    destruct (proj2 (HostedPanel.correct b R (view g) reject disabled [] B H reports
        A (contract g) remains q0 l0 q D Q) d _ F V) as [last [l [_ [G T]]]].
    exists last,l. split;[exact G|]. split;[exact T|].
    pose proof (proj2 (proj2 (proj2 T))) as W. change (published last
       (Session.released (file g) [(entry,z)])) in W. now rewrite E in W.
  Qed.
  (* A refusal can instead describe loss of service. In that case
     the host need supply no fabricated Wasm trap. *)
  Lemma unavailable g:HostedGuard.service (view g) EchoHost.service disabled (fun _ _ _ _ _=>false).
  Proof. intros a V x m s i fp args addr r fn A B C D E F. discriminate. Qed.
End HostedRefusal.
