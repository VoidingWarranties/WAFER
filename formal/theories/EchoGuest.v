(* SPDX-License-Identifier: Apache-2.0 *)
(* The executable host side of a guest session. The first invocation
   installs a sparse image. Later ones retain the heap, globals, table
   and callback history and replace only arguments and entry index. *)
From Sable Require Export HostModule Session.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoGuest.
  Local Open Scope N_scope.
  Import HostModule.
  Local Notation h:=EchoHost.service.
  Definition mutable g:=Session.mutable (file g) (imports g).
  Definition program g:=IndexRam.program (code g) (mutable g).
  Definition model g:=Mailbox.external (code g) (mutable g) (handle g).
  Definition device g:=EchoRam.device CatalogBytes.scalar (types g) (program g).
  Definition fresh g:=HostImage.build (pool g) (file g) (imports g) (bindings g).
  Definition reset g (prev:option EchoRam.live) a:EchoRam.live:=
    let idx:=Session.index a in let args:=Session.args a in
    match prev with
    | None=>([],fresh g idx args)
    | Some old=>
      let entry:=Records.pair (N.of_nat idx) (HostImage.size (pool g) (ast g) (bindings g)) in
      (fst old,IndexRam.put (IndexRam.apply_to (snd old) (Rows.vector 2 0 (map Linear.raw args) []))
         0 0 entry) end.
  Definition prepare g:=Session.prepare h Mailbox.wrap snd Session.attach
    (initial g) (code g) (file g) (imports g) (bindings g) (final g) [].
  Theorem service g:RamPort.refines EchoRam.paired (device g) (model g).
  Proof. apply EchoRam.exact. Qed.
  Theorem available g:Session.available h Mailbox.wrap snd Session.attach (model g)
    (initial g) (code g) (file g) (imports g) (bindings g) (final g) true.
  Proof.
    pose proof (Session.hosted h (initial g) (code g) (file g) (imports g) (bindings g) (final g)
      (handle g) EchoContract.failed
      (fun a _=>HostModule.service g (Session.index a) (Session.args a))) as S.
    assert (J:BoundedPort.monitor (handle g)=handle g)
      by exact (EchoContract.identity (machine g O [])).
    unfold model. rewrite <-J. exact S.
  Qed.
  Theorem load g a prev original:ready g -> RamPort.both EchoRam.paired prev original ->
    EchoRam.paired (reset g prev a) (prepare g original a).
  Proof.
    intro R. destruct prev as [[x old]|],original as [[y j]|];cbn [RamPort.both];try contradiction.
    - intros [U V]. split;[exact U|].
      cbn [reset prepare Session.prepare Session.attach fst snd].
      unfold Rearm.rearm.
      pose proof (HostImage.entry (pool g) (code g) (file g) (imports g) (bindings g)
        (Session.index a) (Session.args a) (objects _ R) (initialized _ R)) as K.
      change (Snapshot.data (image (Session.machine (initial g) (code g) (file g) (imports g)
        (bindings g) (final g) a)) 0 0=Records.pair (N.of_nat (Session.index a))
        (HostImage.size (pool g) (ast g) (bindings g))) in K.
      rewrite K. apply IndexRam.write.
      rewrite (SparseBank.vector 2 _ 0 j). apply IndexRam.append. exact V.
    - intros _. split;[reflexivity|].
      exact (HostImage.exact _ (code g) (file g) _ _ _ (Session.index a) (Session.args a)
        (typed _ R) (objects _ R) (initialized _ R)).
  Qed.
  Definition permission g:=Session.permitted (file g) (imports g) (exports g).
  Definition permitted g a:=Nat.leb (length (ext_t_funcs (imports g))) (Session.index a).
  Definition turn:=(Session.request*Closed.result EchoRam.model)%type.
  Definition runs g:=Session.runs h Mailbox.wrap snd Session.attach (model g)
    (initial g) (code g) (file g) (imports g) (exports g) (bindings g) (final g) [].
  Definition meaning g:=Session.meaning h Mailbox.wrap snd Session.attach (model g)
    (initial g) (code g) (file g) (imports g) (bindings g) (final g) true [].
  Theorem series g ts:ready g -> runs g true None ts -> meaning g None [] (final g) ts.
  Proof.
    intro R. exact (Session.series h _ _ _ _ _ _ _ _ _ _ _ true
      (typed _ R) (fits _ R) (images _ R) (available g) [] ts).
  Qed.
  Theorem publication g ts:runs g true None ts ->
    let events:=Session.schedule (file g) ts in
    Handoff.run Handoff.Idle events=(if Session.released (file g) ts then Handoff.Ready else Handoff.Aborted) /\
    Handoff.count Handoff.starts Handoff.Idle events=
      match Binary.start (file g) with Some _=>1%nat|None=>O end.
  Proof. intro R. exact (Session.publication _ _ _ _ _ _ _ _ _ _ _ _ _ _ R). Qed.
End EchoGuest.
