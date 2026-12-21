(* SPDX-License-Identifier: Apache-2.0 *)
(* Cross-check the declared entry, full mutable state, callbacks and
   answer at every turn. A service exception is a distinct protocol:
   a successful request followed by a fault on the reply, plus an
   actual reducing callee with a trapping result. *)
From WAFER Require Export PulseRun RelayEqual RelayPromise.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayScreen.
  Import EchoHost RelayBank RelayWorld.
  Local Open Scope N_scope.
  Local Notation device:=RelayPromise.device.
  Local Notation response:=(Closed.result bank).
  Local Opaque RelayEqual.equal PulseRun.run Closed.run device.
  Definition start t:=RelayBank.begin (origin t) (owner t) (task t).
  Definition error (es:list Peripheral.event):=
    match rev es with
    | Peripheral.Failed (Peripheral.Command 10 i 8 false)::
      Peripheral.Write (Peripheral.Command 10 j 8 false) _::_=>i=?j
    | _=>false end.
  Definition output t (z:response):=
    let c:=Closed.status z in let b:=Closed.state z in
    match answer t,raised b with
    | result_trap,None=>(0<?c)&&(c<=?7)
    | result_trap,Some _=>(c=?10) && error (Closed.log z)
    | result_values vs,None=>(c=?0) && match vs,Session.result (task t) with
      | [],None=>true
      | [v],Some ty=>if value_type_eq_dec (typeof v) ty then
          match Snapshot.get (slots b) 2 0 with Some n=>n=?Linear.raw v|None=>false end
        else false
      | _,_=>false end
    | _,_=>false end.
  Definition accepts t (z:response):=
    let b:=Closed.state z in
    if list_eq_dec arguments (events b) (callbacks t) then
      output t z && RelayEqual.equal (objects b) (final t)
    else false.
  Definition test t:=
    match PulseRun.run (device (owner t)) 4096 (start t) with
    | Some z=>accepts t z
    | None=>false end.
  Definition outcome t (z:response):=
    let b:=Closed.state z in let c:=Closed.status z in
    events b=callbacks t /\ objects b=final t /\
    match answer t,raised b with
    | result_trap,None=>0<c<=7
    | result_trap,Some x=>c=10 /\ error (Closed.log z)=true /\ RelayPromise.trapped b x
    | result_values vs,None=>c=0 /\
        match vs with
        | []=>Session.result (task t)=None
        | [v]=>Session.result (task t)=Some (typeof v) /\
          Snapshot.get (slots b) 2 0=Some (Linear.raw v)
        | _=>False end
    | _,_=>False end.
  Definition finished t z:=
    Closed.run (device (owner t)) 4096 (start t) Peripheral.Idle PhysicalState.empty=Some z /\
    outcome t z.
  Lemma agree t z:RelayFixed.fixed (live (origin t)) (final t) ->
    RelayPromise.valid (live (origin t)) (Closed.state z) -> accepts t z=true -> outcome t z.
  Proof.
    intros [F G] H. unfold accepts,outcome.
    destruct (list_eq_dec arguments _ _) as [E|];[|discriminate].
    rewrite andb_true_iff. intros [A B]. split;[exact E|].
    split.
    - apply RelayEqual.exact;[|exact B]. destruct (proj1 H) as [P Q]. split;congruence.
    - unfold output in A. destruct (answer t) as [[|v [|w vs]]|],(raised (Closed.state z)) as [x|] eqn:X;
        try discriminate;rewrite andb_true_iff in A;destruct A as [J K];try apply N.eqb_eq in J.
      + destruct (Session.result _);[discriminate|now split].
      + destruct (Session.result _) as [ty|];[|discriminate].
        destruct (value_type_eq_dec _ _) as [->|];[|discriminate].
        destruct (Snapshot.get _ _ _) as [n|];[|discriminate]. apply N.eqb_eq in K. now subst.
      + discriminate.
      + exact (conj J (conj K (RelayPromise.failure _ _ _ H X))).
      + split;[now apply N.ltb_lt|now apply N.leb_le].
  Qed.
  Theorem checked t:RelayFixed.fixed (live (origin t)) (final t) ->
    test t=true -> exists z,finished t z.
  Proof.
    intros A. unfold test. rewrite PulseRun.exact.
    destruct (Closed.run _ _ _ _ _) as [z|] eqn:E;[|discriminate].
    intro C. exists z. split;[assumption|]. apply agree;[assumption| |assumption].
    exact (RelayPromise.frame _ _ _ _ _ _ _ E (conj (RelayFixed.id _) I)).
  Qed.
End RelayScreen.
