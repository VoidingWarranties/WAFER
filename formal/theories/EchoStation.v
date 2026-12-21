(* SPDX-License-Identifier: Apache-2.0 *)
(* Hosted controller behind the same pin-level guard. The only source
   of guest data is a checked boot grant. Publication and completion
   are commands from the guard, not guessed from the last memory beat. *)
From WAFER Require Export EchoPort EchoChoice GlobalRead.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module EchoStation.
  Local Open Scope N_scope.
  Local Opaque EchoBoot.finish BootRam.device BootRam.start EchoGuest.reset EchoGuest.fresh.
  Local Notation live:=EchoRam.live.
  Local Notation image:=EchoPort.image.
  Local Notation guest:=EchoPort.guest.
  Inductive state:=
    | Loading (xs:list N) (n:N) (ys:list N) (m:IndexRam.ram)
    | Configured (g:image)
    | Starting (g:image) (m:live)
    | Idle (g:image) (last:option live)
    | Running (g:image) (a:Session.request) (m:live)
    | Aborted (reason:N) (calls:EchoRam.log).
  Definition initial xs n ys:=Loading xs n ys (BootRam.start xs n ys).
  Definition access s tag header fetch addr data:=
    let step (io:Peripheral.port live) m resume k:=if tag=?k then
      let '(u,f,v):=EchoPort.service io m header fetch addr data in Some (resume u,f,v)
      else None in
    match s with
    | Loading xs n ys m=>if tag=?0 then
        let '(u,f,v):=EchoPort.service BootRam.device m header fetch addr data in
        Some (Loading xs n ys u,f,v) else None
    | Starting g m=>step (EchoPort.io g) m (Starting g) 1
    | Running g a m=>step (EchoPort.io g) m (Running g a) 2
    | _=>None end.
  Definition admit g:=
    let p:=EchoPort.configure g in
    match Entry.start (HostModule.file g) with
    | None=>(Configured p,1)
    | Some a=>(Starting p (EchoGuest.reset g None a),2) end.
  Definition reason d:=match d with
    | EchoBoot.Reject why=>Receipt.code why
    | EchoBoot.Full=>7|_=>0 end.
  Definition prepare s:=match s with
    | Loading xs n ys m=>
      let d:=EchoBoot.finish xs n ys m 0 in
      match d with
      | EchoBoot.Admit g=>Some (admit g)
      | _=>Some (Aborted (reason d) [],0) end
    | _=>None end.
  Definition publish s:=match s with
    | Configured g=>Some (Idle g None)
    | Starting g m=>Some (Idle g (Some m))
    | _=>None end.
  Definition first (last:option live):=match last with None=>true|Some _=>false end.
  Definition invoke s k vs:=match s with
    | Idle g last=>
      match EchoChoice.choose (guest g) (first last) (Some (k,vs)) with
      | None=>None
      | Some a=>Some (Running g a (EchoGuest.reset (guest g) last a)) end
    | _=>None end.
  Definition value a (m:live):=match Session.result a with
    | None=>None|Some _=>Some (IndexRam.data (snd m) 2 0) end.
  Definition returned s status:=match s with
    | Running g a m=>Some (if status=?10 then Aborted status (fst m) else Idle g (Some m),
        if status=?0 then value a m else None)
    | _=>None end.
  Definition failure s status:=match s with
    | Loading xs n ys m=>reason (EchoBoot.finish xs n ys m status)
    | Aborted why _=>why|_=>0 end.
  Definition log s:EchoRam.log:=match s with
    | Idle _ (Some m)|Running _ _ m|Starting _ m=>fst m
    | Aborted _ x=>x|_=>[] end.
  Definition cells g (last:option live):=
    match last with Some m=>snd m|None=>EchoGuest.fresh g O [] end.
  Definition read g last key:=match GlobalRead.lookup key (mod_exports (HostModule.ast g)) with
    | None=>None|Some j=>RamPort.global (cells g last) (N.of_nat j) end.
  Definition fetch s key:=match s with
    | Idle g last=>read (guest g) last key|_=>None end.
  Lemma start xs n ys m g:
    EchoBoot.finish xs n ys m 0=EchoBoot.Admit g ->
    prepare (Loading xs n ys m)=Some (admit g) /\
    HostModule.ready g /\
    match Entry.start (HostModule.file g) with
    | None=>admit g=(Configured (EchoPort.configure g),1) /\ Binary.start (HostModule.file g)=None
    | Some a=>admit g=(Starting (EchoPort.configure g) (EchoGuest.reset g None a),2) /\
        EchoChoice.permits g true a /\ Session.key a=None end.
  Proof.
    intro D. split;[unfold prepare;now rewrite D|].
    split;[exact (proj1 (EchoBoot.grant _ _ _ _ _ _ D))|].
    unfold admit. destruct (Entry.start _) as [a|] eqn:E;split;try reflexivity.
    - exact (Entry.begin_at _ _ _ E).
    - exact (proj1 (Entry.absent _) E).
  Qed.
  Lemma permitted g last k vs next:
    invoke (Idle g last) k vs=Some next ->
    exists a,EchoChoice.permits (guest g) (first last) a /\
      EchoChoice.key a=Some (k,vs) /\
      next=Running g a (EchoGuest.reset (guest g) last a).
  Proof.
    cbn [invoke]. destruct (EchoChoice.choose _ _ _) as [a|] eqn:E;[|discriminate].
    intro K. injection K as <-. exists a. destruct (EchoChoice.allowed _ _ _ _ E) as [A B].
    exact (conj A (conj B eq_refl)).
  Qed.
  Lemma exported g (s:EchoHost.store) i snap last key j k:
    HostModule.ready g ->
    In (Build_module_export key (GlobalRead.desc j)) (mod_exports (HostModule.ast g)) ->
    nth_error (inst_globs i) j=Some k -> Variables.globals snap s i ->
    IndexRam.models (cells g last) snap ->
    exists v,nth_error (s_globals s) k=Some v /\
      fetch (Idle (EchoPort.configure g) last) (map Byte.to_N key)=Some (Linear.raw (g_val v)).
  Proof.
    intros R J K [_ G] M. destruct (G _ _ K) as [v [E V]].
    destruct (HostModule.typed _ R) as [_ [_ [_ [_ [_ [_ [U _]]]]]]].
    exists v. split;[exact E|]. change (read g last (map Byte.to_N key)=Some (Linear.raw (g_val v))).
    unfold read. rewrite (GlobalRead.exported _ _ _ U J),(RamPort.global_read _ _ M). exact V.
  Qed.
  Lemma result a (m:live) y snap:EchoRam.paired m (y,snap) ->
    value a m=match Session.result a with None=>None|Some _=>Some (Snapshot.data snap 2 0) end.
  Proof.
    intros [_ H]. unfold value. destruct (Session.result a);[|reflexivity].
    change (IndexRam.models (snd m) snap) in H. unfold IndexRam.data,Snapshot.data. now rewrite H.
  Qed.
End EchoStation.
