(* SPDX-License-Identifier: Apache-2.0 *)
(* Combinational request and response, followed by one clock of the
   off-chip serializer. No CPU state or decoded instruction as input. *)
From WAFER Require Export GuardShift.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words Peripheral PhysicalState Transactions.
Module GuardPort.
  Local Open Scope N_scope.
  Record regs:= R {
    beat:nat; idx:nat; header:N; fetching:bool; addr:N; partial:N; response:N
  }.
  Definition zero:=R 0 0 0 false 0 0 0.
  Definition head s:=Nat.eqb (beat s) 0.
  Definition payload s:=Nat.eqb (beat s) 5.
  Definition writing s:=bit 7 (header s).
  Definition last s:=N.to_nat (field 4 3 (header s)).
  Definition final s:=Nat.eqb (idx s) (last s).
  Definition first s:=Nat.eqb (idx s) 0.
  Definition sending s:=payload s && negb (writing s).
  Definition transfer s:=payload s && (if writing s then final s else first s).
  Definition value s tx:=GuardShift.load (partial s) tx (idx s).
  Definition data s tx:=if writing s then value s tx else 0.
  Definition query s:=Command (clip 4 (header s)) (addr s) (bytes (header s)) (fetching s).
  Definition halted f:=bit 5 f.
  Definition valid f:=bit 2 f.
  Definition interrupted s tx f:=
    (negb (head s) && negb (valid f)) || (halted f && valid f) ||
    (halted f && xorb (bit 6 f) (negb (tx=?0))).
  Definition format s tx f:=
    Bool.eqb (bit 3 f) (head s) && Bool.eqb (bit 4 f) (sending s) &&
    (negb (bit 7 f) || (bit 3 f && (tx=?1))) && negb (halted f) && negb (bit 6 f).
  Definition allowed boot s:=Protection.allowed boot (writing s) (query s).
  Definition bad boot s tx f:=negb (format s tx f) || (transfer s && negb (allowed boot s)).
  Definition request on boot s tx f:=
    on && valid f && negb (bad boot s tx f) && transfer s.
  Record reply_pins:= Pins {ready:bool;fault:bool;word:N}.
  Definition ack on boot s tx f p:=
    on && valid f && (negb (request on boot s tx f) || ready p).
  Definition error on boot s tx f p:=
    ack on boot s tx f p && (bad boot s tx f || (request on boot s tx f && fault p)).
  Definition control on boot s tx f p:=
    if error on boot s tx f p then 3 else if ack on boot s tx f p then 1 else 0.
  Definition buffer s p:=if first s then word p else response s.
  Definition receive on boot s tx f p:=
    if ack on boot s tx f p && negb (error on boot s tx f p) && sending s
    then buffer s p mod 256 else 0.
  Definition accept s tx f p:=
    if head s then R 1 0 tx (bit 7 f) 0 0 (response s) else
    if negb (payload s) then R (S (beat s)) (idx s) (header s) (fetching s)
      (GuardShift.shift (addr s) tx) (partial s) (response s) else
    R (if final s then O else beat s) (if final s then O else S (idx s))
      (header s) (fetching s) (addr s) (if writing s then value s tx else partial s)
      (if writing s then response s else buffer s p / 256).
  Definition next on boot s tx f p:=
    if negb on || error on boot s tx f p || interrupted s tx f || halted f then zero
    else if ack on boot s tx f p then accept s tx f p else s.
  Theorem reset boot s tx f p :
    request false boot s tx f=false /\ control false boot s tx f p=0 /\
    receive false boot s tx f p=0 /\ next false boot s tx f p=zero.
  Proof. now repeat split. Qed.
  Lemma offering on boot s tx f :
    request on boot s tx f=true ->
    on=true /\ valid f=true /\ bad boot s tx f=false /\
      transfer s=true /\ allowed boot s=true /\ interrupted s tx f=false /\ halted f=false.
  Proof.
    unfold request. rewrite !andb_true_iff, negb_true_iff.
    intros [[[-> V] B] T]. pose proof B as B0. unfold bad in B. rewrite T in B.
    apply orb_false_iff in B as [F A]. cbn [andb] in A.
    apply negb_false_iff in F,A. unfold format in F.
    repeat rewrite andb_true_iff in F.
    destruct F as [[_ H] _]. apply negb_true_iff in H.
    unfold interrupted. rewrite V,T,H,A,B0,andb_false_r. now repeat split.
  Qed.
  Theorem stalled on boot s tx f p :
    request on boot s tx f=true -> ready p=false ->
    control on boot s tx f p=0 /\ receive on boot s tx f p=0 /\
      next on boot s tx f p=s.
  Proof.
    intros Q W. destruct (offering _ _ _ _ _ Q) as [U [V [_ [_ [_ [I H]]]]]].
    unfold control,receive,next,error,ack. rewrite Q,W,U,V,I,H. now repeat split.
  Qed.
  Theorem failed on boot s tx f p :
    error on boot s tx f p=true ->
    control on boot s tx f p=3 /\ receive on boot s tx f p=0 /\
      next on boot s tx f p=zero.
  Proof.
    intro E. unfold control,receive,next. rewrite E,!andb_false_r,orb_true_r.
    now repeat split.
  Qed.
  (* The external record store may leave garbage on every unsampled pin.
     A completed request returns its effect and the response on that edge. *)
  Record effect (M:Type):= Effect {pins:reply_pins; state:M; log:list event}.
  Arguments Effect {_} _ _ _.
  Arguments pins {_} _.
  Arguments state {_} _.
  Arguments log {_} _.
  Definition refuse {M} (m:M) q noise:=Effect (Pins true true (word noise)) m [Failed q].
  Section Service.
    Context {M:Type} (io:port M).
    Definition commit (m:M) wr q v noise:=
      if wr:bool then
        match write io m q v with
        | None=>refuse m q noise
        | Some t=>Effect (Pins true false (word noise)) t [Write q v] end
      else
        match read io m q with
        | None=>refuse m q noise
        | Some (t,x)=>Effect (Pins true false (x mod 2^64)) t [Read q x] end.
    Definition service on boot s tx f (m:M) noise:=
      if request on boot s tx f && ready noise
      then commit m (writing s) (query s) (data s tx) noise
      else Effect noise m [].
    Definition log_of on boot s tx f (m:M) noise:=
      if on && valid f && bad boot s tx f then [Failed (query s)]
      else log (service on boot s tx f m noise).
    Definition sample on boot s tx f (m:M) noise:=pins (service on boot s tx f m noise).
    Definition returned on boot s tx f m noise:=
      let p:=sample on boot s tx f m noise in
      Cycle.pads (receive on boot s tx f p) (control on boot s tx f p).
    Definition updated on boot s tx f m noise:=
      next on boot s tx f (sample on boot s tx f m noise).
    Lemma paused on boot s tx f m noise :
      request on boot s tx f=true -> ready noise=false ->
      service on boot s tx f m noise=Effect noise m [] /\
      log_of on boot s tx f m noise=[] /\ returned on boot s tx f m noise=Closed.idle /\
      updated on boot s tx f m noise=s.
    Proof.
      intros Q W. destruct (offering _ _ _ _ _ Q) as [_ [_ [B _]]].
      unfold log_of,returned,updated,sample,service. rewrite Q,W,B,andb_false_r.
      cbn [andb pins log]. destruct (stalled _ _ _ _ _ _ Q W) as [C [R X]].
      rewrite C,R,X,andb_false_r. now repeat split.
    Qed.
    Lemma disabled boot s tx f m noise :
      service false boot s tx f m noise=Effect noise m [] /\
      log_of false boot s tx f m noise=[] /\ updated false boot s tx f m noise=zero.
    Proof. now repeat split. Qed.
  End Service.
End GuardPort.
