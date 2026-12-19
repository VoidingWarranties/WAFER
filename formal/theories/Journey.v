(* SPDX-License-Identifier: Apache-2.0 *)
(* Productive refinement, independent of the choice of service. Every
   prefix can be extended to completion or to a matching Wasm prefix
   with at least the requested number of actual reductions. *)
From Sable Require Export Initial Frontier Reductions.
From Coq Require Import List NArith ZArith Bool Lia Wf_nat.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Sable.Display.Display.
Module Journey.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module C:=Trail.
  Module D:=Procedures.
  Module F:=FrameClock.
  Module R:=Runtime.
  Section Execution.
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Context {M:Type} (io:Peripheral.port M) (pack:X->Snapshot.store->M)
      (imports:bool) (p:program) (root:option value_type).
    Definition covers n x st es y st' ys :=
      (imports=false -> y=x) /\ Reductions.covers h n x st es y st' ys.
    Lemma trans k i j x st es y st' ys z st'' zs :
      (k<=i+j)%nat -> covers i x st es y st' ys -> covers j y st' ys z st'' zs ->
      covers k x st es z st'' zs.
    Proof.
      intros L [B E] [C Y]. split;[intro V;now rewrite (C V),(B V)|].
      exact (Reductions.trans h _ _ _ _ _ _ _ _ _ _ _ _ L E Y).
    Qed.
    Definition used (m:M) s n :=
      exists k u tmp log,(k<n)%nat /\ Path.moves io m Peripheral.Idle s k log tmp Peripheral.Idle u /\
        Enter.full u.
    Definition meaning m s n log out status last :=
      (status=0 /\ exists v,S.types (T.vals v)=sigs root /\
        last=Flow.stack (T.vals v) /\
        Operands.stack out (H.len (T.vals v)) (T.vals v)) \/
      (1<=status<=7 /\ last=[AI_trap]) \/
      (status=9 /\ used m s n) \/
      (status=10 /\ imports=true /\ exists q,Peripheral.region q=10 /\
         In (Peripheral.Failed q) log).
    Definition begins (x:X) st m s es k :=
      @D.prepared hf imports p st /\ objects p st m /\
      R.step h x imports p root st m s es k.
    Definition result x st m s es z :=
      exists y st' out last,
      Closed.state z=pack y out /\ objects p st' out /\ @D.prepared hf imports p st' /\
      meaning (pack x m) s (Closed.clocks z) (Closed.log z) out (Closed.status z) last /\
      covers 0 x st es y st' last.
    Inductive phase x st m s es k : Prop :=
    | advance y st' out t ys j n log i :
      (0<n)%nat ->
      Path.moves io (pack x m) Peripheral.Idle s n log (pack y out) Peripheral.Idle t ->
      begins y st' out t ys j -> covers i x st es y st' ys ->
      ((1<=i)%nat \/ (j<k)%nat) -> phase x st m s es k
    | finish z :
      Closed.run io (Closed.clocks z) (pack x m) Peripheral.Idle s=Some z ->
      result x st m s es z -> phase x st m s es k.
    Definition service := forall x st m s es k,
      begins x st m s es k -> phase x st m s es k.
    Definition terminates x st m s es :=
      exists z,Closed.run io (Closed.clocks z) (pack x m) Peripheral.Idle s=Some z /\
        result x st m s es z.
    Definition ahead x st m s es d :=
      exists y st' out t ys j n log,(d<=n)%nat /\
        Path.moves io (pack x m) Peripheral.Idle s n log (pack y out) Peripheral.Idle t /\
        begins y st' out t ys j /\ covers d x st es y st' ys.

    Lemma prior x st m s es y st' out t ys n log i :
      Path.moves io (pack x m) Peripheral.Idle s n log (pack y out) Peripheral.Idle t ->
      covers i x st es y st' ys -> terminates y st' out t ys -> terminates x st m s es.
    Proof.
      intros P C [z [T0 [u [st'' [final [zs [L [O [K [G A]]]]]]]]]].
      exists (Path.add n log z). split;[exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ P T0)|].
      exists u,st'',final,zs. split;[exact L|]. split;[exact O|]. split;[exact K|]. split.
      - cbn [Path.add Closed.clocks Closed.log Closed.status].
        destruct G as [B|[B|[[B [j [a [q [l [J [Y F0]]]]]]]|[B [I0 [d [E V]]]]]]].
        + now left.
        + right. now left.
        + right. right. left. split;[exact B|]. exists (n+j)%nat,a,q,(log++l).
          split;[lia|exact (conj (Path.compose P Y) F0)].
        + right. right. right. split;[exact B|]. split;[exact I0|]. exists d.
          split;[exact E|apply in_or_app;now right].
      - eapply trans;[|exact C|exact A]. lia.
    Qed.
    Lemma earlier x st m s es y st' out t ys n log i a b :
      (a<=n+ b)%nat -> (a<=i+ b)%nat ->
      Path.moves io (pack x m) Peripheral.Idle s n log (pack y out) Peripheral.Idle t ->
      covers i x st es y st' ys ->
      terminates y st' out t ys \/ ahead y st' out t ys b ->
      terminates x st m s es \/ ahead x st m s es a.
    Proof.
      intros L U P C [R0|[z [st'' [final [u [zs [k [j [fs [V [G [Y A]]]]]]]]]]]].
      - left. exact (prior _ _ _ _ _ _ _ _ _ _ _ _ _ P C R0).
      - right. exists z,st'',final,u,zs,k,(n+j)%nat,(log++fs).
        split;[lia|]. split;[exact (Path.compose P G)|]. split;[exact Y|].
        exact (trans _ _ _ _ _ _ _ _ _ _ _ _ U C A).
    Qed.

    Theorem productive :
      service -> forall d k x st m s es,begins x st m s es k ->
        terminates x st m s es \/ ahead x st m s es d.
    Proof.
      intros A d. induction d as [|d IH].
      - intros k x st m s es B. right. exists x,st,m,s,es,k,0%nat,[].
        split;[lia|]. split;[exact Path.empty|]. split;[exact B|].
        split;[reflexivity|]. intro f. exists 0%nat. split;[lia|apply Reductions.zero].
      - intro k. induction k as [k J] using lt_wf_ind.
        intros x st m s es B. destruct (A _ _ _ _ _ _ B) as [y st' out t ys j n log i N P Y C [V|V]|z H0 Q0].
        + eapply earlier;[| |exact P|exact C|exact (IH _ _ _ _ _ _ Y)];lia.
        + eapply earlier;[| |exact P|exact C|exact (J j V _ _ _ _ _ Y)];lia.
        + left. now exists z.
    Qed.
    Theorem complete x st m s es k z :
      service -> begins x st m s es k ->
      Frontier.observed io (pack x m) Peripheral.Idle s z ->
      Closed.run io (Closed.clocks z) (pack x m) Peripheral.Idle s=Some z /\
        result x st m s es z.
    Proof.
      intros A B V.
      destruct (productive A (Closed.clocks z) _ _ _ _ _ _ B)
        as [[w [E C]]|[y [st' [out [t [ys [j [n [log [L [P _]]]]]]]]]]].
      - rewrite (Frontier.decided _ _ _ _ _ V _ _ E). now split.
      - pose proof (Frontier.cost _ _ _ _ _ _ _ _ _ _ P V). lia.
    Qed.
    Corollary diverges x st m s es k :
      service -> begins x st m s es k ->
      (forall n,Closed.run io n (pack x m) Peripheral.Idle s=None) ->
      forall d,ahead x st m s es d.
    Proof.
      intros A B W0 d. destruct (productive A d _ _ _ _ _ _ B) as [[z [E _]]|H0].
      - now rewrite W0 in E.
      - exact H0.
    Qed.
  End Execution.
End Journey.
