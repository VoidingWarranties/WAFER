(* SPDX-License-Identifier: Apache-2.0 *)
(* This is the extraction boundary. Boot owns the whole private bank.
   Completing it discards that bank, even on rejection. After a grant
   both start and exports use the existing persistent hosted store. *)
From Sable Require Export TreeDock Runner.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeRunner.
  Local Open Scope N_scope.
  Local Opaque TreeDock.device TreeDock.initial TreeFinish.observed
    EchoGuest.device EchoGuest.reset EchoGuest.fresh.
  Inductive state:=
    | Loading (xs:list N) (n:N) (ys:list N) (m:TreeDock.bank)
    | Guest (s:EchoStation.state).
  Inductive phase:=Boot | Start | Aborted | Active.
  Definition inputs (catalog:option (N*list N)):=
    match catalog with Some p=>p|None=>(0,[]) end.
  Definition initial xs catalog:=
    let '(n,ys):=inputs catalog in Loading xs n ys (TreeDock.initial xs n ys).
  Definition access s tag header fetch addr data:=
    let step (io:Peripheral.port EchoRam.live) m resume k:=if tag=?k then
      let '(u,f,v):=TreeEchoPort.service io m header fetch addr data in Some (Guest (resume u),f,v)
      else None in
    match s with
    | Loading xs n ys m=>if tag=?0 then
        let '(u,f,v):=TreeEchoPort.service TreeDock.device m header fetch addr data in
        Some (Loading xs n ys u,f,v) else None
    | Guest (EchoStation.Starting g m)=>step (EchoPort.io g) m (EchoStation.Starting g) 1
    | Guest (EchoStation.Running g a m)=>step (EchoPort.io g) m (EchoStation.Running g a) 2
    | _=>None end.
  Definition reason d:=match d with
    | TreeStage.Reject r=>Receipt.code r
    | TreeStage.BadCatalog=>6
    | TreeStage.Full=>7
    | _=>0 end.
  Definition stage d:=match d with
    | TreeStage.Admit g=>let '(s,k):=EchoStation.admit g in (Guest s,k)
    | _=>(Guest (EchoStation.Aborted (reason d) []),0) end.
  Definition prepare s:=match s with
    | Loading xs n ys m=>Some (stage (TreeFinish.observed xs n ys m 0))
    | Guest _=>None end.
  Definition publish s:=match s with
    | Guest x=>option_map Guest (EchoStation.publish x)|_=>None end.
  Definition invoke s k vs:=match s with
    | Guest x=>option_map Guest (EchoStation.invoke x k vs)|_=>None end.
  Definition returned s status:=match s with
    | Guest x=>option_map (fun p=>(Guest (fst p),snd p)) (EchoStation.returned x status)
    | _=>None end.
  Definition fetch s k:=match s with
    | Guest x=>EchoStation.fetch x k|_=>None end.
  Definition failure s (_:N):=match s with
    | Guest (EchoStation.Aborted why _)=>why
    | _=>0 end.
  Definition current s:=match s with
    | Loading _ _ _ _=>Boot
    | Guest (EchoStation.Starting _ _)=>Start
    | Guest (EchoStation.Aborted _ _)=>Aborted
    | _=>Active end.
  Definition history s:=match s with
    | Guest x=>map (map Runner.render) (rev_append (EchoStation.log x) [])|_=>[] end.
  Theorem sealed s:prepare (Guest s)=None /\
    (forall h f i v,access (Guest s) 0 h f i v=None).
  Proof. split;[reflexivity|]. destruct s;reflexivity. Qed.
  Theorem once s next k:prepare s=Some (next,k) -> exists t,next=Guest t.
  Proof.
    destruct s as [xs n ys m|];[|discriminate]. cbn [prepare].
    destruct (TreeFinish.observed _ _ _ _ _) as [g| | | |];cbn [stage];
      try solve [intro H;injection H as <- <-;eexists;reflexivity].
    destruct (EchoStation.admit g). intro H. injection H as <- <-. eexists. reflexivity.
  Qed.
  Theorem private xs n ys m tag h f i v:
    access (Loading xs n ys m) tag h f i v=
    if tag=?0 then
      let '(u,x,w):=TreeEchoPort.service TreeDock.device m h f i v in
        Some (Loading xs n ys u,x,w)
    else None.
  Proof. reflexivity. Qed.
  Theorem shared g m a tag h f i v:
    access (Guest (EchoStation.Starting (EchoPort.configure g) m)) tag h f i v=
      (if tag=?1 then
        let '(u,x,w):=TreeEchoPort.service (TreeEchoPort.load g) m h f i v in
        Some (Guest (EchoStation.Starting (EchoPort.configure g) u),x,w) else None) /\
    access (Guest (EchoStation.Running (EchoPort.configure g) a m)) tag h f i v=
      (if tag=?2 then
        let '(u,x,w):=TreeEchoPort.service (TreeEchoPort.load g) m h f i v in
        Some (Guest (EchoStation.Running (EchoPort.configure g) a u),x,w) else None).
  Proof. now split. Qed.
  Theorem admission g:
    let t:=EchoPort.configure g in
    stage (TreeStage.Admit g)=
    match Entry.start (HostModule.file g) with
    | None=>(Guest (EchoStation.Configured t),1)
    | Some a=>(Guest (EchoStation.Starting t (EchoGuest.reset g None a)),2) end.
  Proof. unfold stage,EchoStation.admit. destruct (Entry.start _);reflexivity. Qed.
  Theorem rejection d:(forall g,d<>TreeStage.Admit g) ->
    stage d=(Guest (EchoStation.Aborted (reason d) []),0).
  Proof. destruct d;[intros H;contradiction (H _ eq_refl)|reflexivity..]. Qed.
  Definition idle g prev:=Guest (EchoStation.Idle (EchoPort.configure g) prev).
  Theorem published g:
    publish (Guest (EchoStation.Configured (EchoPort.configure g)))=Some (idle g None) /\
    forall m,publish (Guest (EchoStation.Starting (EchoPort.configure g) m))=Some (idle g (Some m)).
  Proof. now split. Qed.
  Theorem permitted g prev k vs next:invoke (idle g prev) k vs=Some next ->
    exists a,EchoChoice.permits g (EchoStation.first prev) a /\ EchoChoice.key a=Some (k,vs) /\
      next=Guest (EchoStation.Running (EchoPort.configure g) a (EchoGuest.reset g prev a)).
  Proof.
    unfold idle. cbn [invoke]. destruct (EchoStation.invoke _ _ _) eqn:C;[|discriminate].
    intro H. injection H as <-.
    destruct (EchoStation.permitted _ _ _ _ _ C) as [a [T [L ->]]]. exists a. now split.
  Qed.
  Theorem result g a m y snap c:EchoRam.paired m (y,snap) -> c<>10 ->
    returned (Guest (EchoStation.Running (EchoPort.configure g) a m)) c=
    Some (idle g (Some m),
      if c=?0 then match Session.result a with
      | None=>None|Some _=>Some (Snapshot.data snap 2 0) end else None).
  Proof.
    intros P H. unfold returned,EchoStation.returned.
    rewrite (proj2 (N.eqb_neq _ _) H),(EchoStation.result _ _ _ _ P). reflexivity.
  Qed.
  Definition measure xs catalog fuel:=
    let '(n,ys):=inputs catalog in TreeDock.measure xs n ys fuel.
End TreeRunner.
