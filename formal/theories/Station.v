(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable service for a single installation. The untrusted driver
   supplies the inputs of the complete record port and the public phase
   signals. Every boot or guest record uses the same function. *)
From Sable Require Export Entry BootRam RamLink.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Station.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file BootRam.start BootRam.layout
    SparseGuest.build RamGuest.program.
  Record bank:=Bank {devices:IndexRam.rom; cells:IndexRam.ram}.
  Definition answer b (q:GuardBus.offer) noise:=
    let a:=GuardStore.access (RamPort.device (devices b)) q (cells b) noise in
    (Bank (devices b) (GuardPort.state a),GuardPort.pins a).
  Definition service b header fetch addr data:=
    let q:=GuardBus.Offer true header fetch addr data in
    let '(out,p):=answer b q (GuardPort.Pins true false 0) in
    (out,GuardPort.fault p,GuardPort.word p).
  Theorem complete b header fetch addr data:
    let q:=GuardBus.Offer true header fetch addr data in
    let a:=GuardStore.access (RamPort.device (devices b)) q (cells b) (GuardPort.Pins true false 0) in
    let '(u,f,w):=service b header fetch addr data in
    devices u=devices b /\ cells u=GuardPort.state a /\
      GuardPort.Pins true f w=GuardPort.pins a /\ w<2^64.
  Proof.
    intros q a. pose proof (GuardStore.reply_bound (RamPort.device (devices b)) q (cells b)
      (GuardPort.Pins true false 0) eq_refl) as W.
    assert (E:GuardPort.ready (GuardPort.pins a)=true).
    { unfold a,q,GuardStore.access. cbn [GuardBus.valid GuardPort.ready andb].
      unfold GuardPort.commit. destruct (PhysicalState.bit _ _).
      - destruct (Peripheral.write _ _ _ _);reflexivity.
      - destruct (Peripheral.read _ _ _) as [[u v]|];reflexivity. }
    unfold service,answer. fold q a. split;[reflexivity|]. split;[reflexivity|]. split;[|exact W].
    rewrite <-E at 1. destruct (GuardPort.pins a). reflexivity.
  Qed.
  Definition cold xs:=Bank BootRam.layout (BootRam.start xs 0 []).
  Record image:=Image {
    code:list N;
    file:Binary.file;
    exports:list extern_t;
    wiring:IndexRam.rom
  }.
  Definition configure xs b es:=Image xs b es (RamGuest.program xs b).
  Definition predict xs r status:=RamRead.decision xs 0 [] (cells r) status.
  Inductive disposition:=Refuse (reason:N)|Allow (guest:image).
  Definition finish xs r status:=
    match predict xs r status with
    | Some (Compact.Prepared b [] es [])=>
      if ClosedSource.fits xs b then Allow (configure xs b es) else Refuse 7
    | Some (Compact.Rejected err)=>Refuse (Receipt.code err)
    | _=>Refuse 0 end.
  Definition boot guest:=Entry.start (file guest).
  Definition lookup guest:=Entry.request (file guest) (exports guest).
  Definition select guest (prev:option bank) a:=
    Bank (wiring guest) (RamGuest.reset (file guest) (option_map cells prev) a).
  Definition result a m:=
    match Session.result a with None=>None|Some _=>Some (IndexRam.data (cells m) 2 0) end.
  Lemma granted xs r status g:finish xs r status=Allow g ->
    exists b es,g=configure xs b es /\ ClosedSource.fits xs b=true /\
      predict xs r status=Some (Compact.Prepared b [] es []).
  Proof.
    unfold finish. destruct (predict xs r status) as [[why|b [|i is] es [|v vs]]|] eqn:P;try discriminate.
    destruct (ClosedSource.fits xs b) eqn:F;[|discriminate]. intro W. injection W as <-.
    exists b,es. auto.
  Qed.
  (* A driver cannot accidentally carry a boot write into the guest
     or issue the start twice. Each event checks its source state. *)
  Inductive state:=
    | Loading (xs:list N) (m:bank)
    | Configured (g:image)
    | Starting (g:image) (m:bank)
    | Idle (g:image) (last:option bank)
    | Running (g:image) (a:Session.request) (m:bank)
    | Aborted (why:N).
  Definition initial xs:=Loading xs (cold xs).
  Definition access s tag header fetch addr data:=
    let step m resume k:=if tag=?k then
      let '(u,f,v):=service m header fetch addr data in Some (resume u,f,v)
      else None in
    match s with
    | Loading xs m=>step m (Loading xs) 0
    | Starting g m=>step m (Starting g) 1
    | Running g a m=>step m (Running g a) 2
    | _=>None end.
  Definition admit g:=match boot g with
    | None=>(Configured g,1)
    | Some a=>(Starting g (select g None a),2) end.
  Definition prepare s:=
    match s with
    | Loading xs m=>
      match finish xs m 0 with
      | Allow g=>Some (admit g)
      | Refuse reason=>Some (Aborted reason,0)
      end
    | _=>None end.
  Definition publish s:=match s with
    | Configured g=>Some (Idle g None)
    | Starting g m=>Some (Idle g (Some m))
    | _=>None end.
  Definition invoke s key vs:=match s with
    | Idle g last=>match lookup g key vs with
      | None=>None
      | Some a=>Some (Running g a (select g last a)) end
    | _=>None end.
  Definition returned s status:=match s with
    | Running g a m=>Some (if status=?10 then Aborted status else Idle g (Some m),
         if status=?0 then result a m else None)
    | _=>None end.
  Definition failure s status:=match s with
    | Loading xs m=>match finish xs m status with Refuse why=>why|_=>0 end
    | Aborted why=>why
    | _=>0 end.
  Lemma permit g last key vs next:
    (last=None -> Entry.start (file g)=None) ->
    invoke (Idle g last) key vs=Some next ->
    exists a,Session.permitted (file g) [] (exports g) (match last with None=>true|_=>false end) a /\
      (exists k,Session.key a=Some k /\ map Byte.to_N k=key /\ map Linear.raw (Session.args a)=vs) /\
      next=Running g a (select g last a).
  Proof.
    intros S T. cbn [invoke] in T. destruct (lookup g key vs) as [a|] eqn:J;[|discriminate].
    injection T as <-. exists a.
    destruct (Entry.authorized _ _ _ _ _ (match last with None=>true|_=>false end)
      ltac:(intro E0;apply S;destruct last;[discriminate|reflexivity]) J) as [V E].
    exact (conj V (conj E eq_refl)).
  Qed.
End Station.
