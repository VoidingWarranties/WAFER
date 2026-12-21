(* SPDX-License-Identifier: Apache-2.0 *)
(* Whole-machine instruction boundaries. A nonempty prefix either
   advances the specification, shortens the unconsumed expression,
   exits, or enters a typed external call. *)
From WAFER Require Export Enter Activation.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Runtime.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module C:=Trail.
  Module D:=Procedures.
  Module F:=FrameClock.
  Definition view x cs:=C.plug cs (Q.term x).
  Definition steps p:=path (rom p) (mut p).
  Definition stopped p m s n out status :=
    exists events,Closed.run (Snapshot.closed (rom p) (mut p)) n m Peripheral.Idle s=
      Some (Closed.Result out status events n).
  Definition capacity p m s n :=
    exists k u tmp,(k<n)%nat /\ steps p m s k tmp u /\ Enter.full u.
  Definition observed p m s n out status r last :=
    (status=0 /\ exists v,S.types (T.vals v)=sigs r /\
       last=Flow.stack (T.vals v) /\
       Operands.stack out (H.len (T.vals v)) (T.vals v)) \/
    (1<=status<=7 /\ last=[AI_trap]) \/
    (status=9 /\ capacity p m s n).
  Lemma zero p m s : steps p m s 0 m s.
  Proof. exists []. exact Path.empty. Qed.
  Lemma extend p m s n tmp t k out status :
    steps p m s n tmp t -> stopped p tmp t k out status -> stopped p m s (n+k) out status.
  Proof.
    intros [ev D0] [ev' Q0]. exists (ev++ev').
    exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ D0 Q0).
  Qed.
  Lemma prior p m s n tmp t k :
    steps p m s n tmp t -> capacity p tmp t k -> capacity p m s (n+k).
  Proof.
    intros R [j [u [q [L [G A]]]]]. exists (n+j)%nat,u,q. split;[lia|].
    exact (conj (join _ _ _ _ _ _ _ _ _ _ R G) A).
  Qed.
  Lemma observed_prefix p m s n tmp t k out status r last :
    steps p m s n tmp t ->
    observed p tmp t k out status r last -> observed p m s (n+k) out status r last.
  Proof.
    intros R [A|[A|[X V]]];[now left|right;now left|].
    right. right. exact (conj X (prior _ _ _ _ _ _ _ R V)).
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Record invariant imports p root (st:store) m s x cs : Prop := {
      prepared:@D.prepared hf imports p st;
      running:Q.running p st m s x;
      chain:C.agrees p m s (Q.returns x) cs;
      bottom:C.root (Q.returns x) cs=root
    }.
    Definition advance (st:store) expr k (st':store) x cs :=
      W.reduction h hs st expr st' (view x cs) \/
       ((Q.rank x<k)%nat /\ forall outer,many st outer expr st' outer (view x cs)).
    Record service p root (st:store) m s expr n c x cs args addr r d (fn:eqtype.Equality.sort hf) : Prop := {
      setup:W.request p m s n c x args r;
      resolves:@W.resolves hf p st c addr args r;
      target:nth_error (s_funcs st) addr=Some (FC_func_host (Tf (map typeof args) (sigs r)) fn);
      desc:F.provided (image p) (c Aux) d;
      params:F.args d=H.len (map typeof args);
      result:F.result d=B.result r;
      external:F.entry d=0;
      no_locals:F.locals d=0;
      suspended:C.agrees p m s (Q.returns x) cs;
      original:C.root (Q.returns x) cs=root;
      reduce:W.reduction h hs st expr st (C.plug cs (W.invoke x args addr))
    }.
    Inductive step imports p root (st:store) m s expr (k:nat) : Prop :=
    | move (st':store) out t x cs n :
        (0<n)%nat -> steps p m s n out t ->
        invariant imports p root st' out t x cs ->
        advance st expr k st' x cs ->
        step imports p root st m s expr k
    | halt n out status last :
        stopped p m s n out status -> objects p st out ->
        observed p m s n out status root last ->
        (forall outer,many st outer expr st outer last) ->
        step imports p root st m s expr k
    | host_call n c x cs args addr r d fn :
        imports=true -> (0<n)%nat ->
        service p root st m s expr n c x cs args addr r d fn ->
        step imports p root st m s expr k.
  End Semantics.

  Lemma rejection p m s first c out t n :
    steps p m s first m c -> Enter.failed p m c out t n ->
    stopped p m s (first+n+1) out 9 /\ capacity p m s (first+n+1) /\ scratch m out.
  Proof.
    intros T0 [R [X [U [V F0]]]]. pose proof (join _ _ _ _ _ _ _ _ _ _ T0 R) as Q0.
    split.
    - pose proof (Unwind.stop _ _ _ _ _ _ _ Q0 U ltac:(rewrite V;lia)) as E. now rewrite V in E.
    - split;[|exact X]. destruct F0 as [A|A].
      + exists first,c,m. split;[lia|]. now split.
      + exists (first+n)%nat,t,out. split;[lia|]. now split.
  Qed.
End Runtime.
