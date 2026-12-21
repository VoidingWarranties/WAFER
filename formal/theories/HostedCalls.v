(* SPDX-License-Identifier: Apache-2.0 *)
(* Caller policy and clocked service are independent. An invocation
   schedule carries the real import list for preparing the guest, and
   tests eligibility of an entry regardless of its implementation. *)
From WAFER Require Export HostedTrace TreeClientCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedCalls.
  Local Open Scope N_scope.
  Import HostedEntry HostedGuard TreeBench TreeBenchCalls.
  Section Publication.
    Context {Y:Type} (b:Binary.file) (es:list extern_t).
    Local Notation legal:=(TreeClientCalls.legal (Y:=Y) b [] es).
    Lemma exports_only ts:legal false ts ->
      Handoff.run Handoff.Ready (flat_map Session.action ts)=Handoff.Ready /\
      Handoff.count Handoff.starts Handoff.Ready (flat_map Session.action ts)=O.
    Proof.
      induction ts as [|[a z] ts IH];intros H;[now split|].
      destruct H as [[N P] [K T]].
      cbn [flat_map Session.action fst snd app]. destruct (Session.key a) eqn:E;[|contradiction].
      unfold Session.finished_event. destruct (Closed.status z=?0);apply IH;exact T.
    Qed.
    Theorem publication ts:legal true ts ->
      let events:=Session.schedule b ts in
      Handoff.run Handoff.Idle events=(if Session.released b ts then Handoff.Ready else Handoff.Aborted) /\
      Handoff.count Handoff.starts Handoff.Idle events=
        match Binary.start b with Some _=>1%nat|None=>O end.
    Proof.
      destruct ts as [|[a z] tail];intro T;unfold Session.schedule,Session.released.
      - specialize (T eq_refl). rewrite T. now split.
      - destruct T as [[N P] [K U]]. pose proof (exports_only _ U) as W.
        cbn [flat_map]. unfold Session.action. cbn [fst snd]. unfold Exports.first in P.
        change (mod_start (Binary.ast b)) with (Binary.start b) in P.
        destruct (Session.key a) as [k|] eqn:E.
        + destruct P as [P _]. rewrite P. unfold Session.finished_event. destruct (Closed.status z=?0);exact W.
        + destruct P as [P _]. rewrite P. unfold Session.finished_event.
          destruct (N.eqb_spec (Closed.status z) 0) as [Z|Z].
          * change (Handoff.run Handoff.Ready (flat_map Session.action tail)=Handoff.Ready /\
              S (Handoff.count Handoff.starts Handoff.Ready (flat_map Session.action tail))=1%nat).
            now rewrite (proj1 W),(proj2 W).
          * assert (tail=[]).
            { destruct tail;[reflexivity|exfalso;exact (Z (proj2 (K ltac:(discriminate)) E))]. }
            subst tail. now split.
    Qed.
  End Publication.
  Local Opaque TreeGuardRun.latch TreeGuardRun.output Sequential.tick TreeBench.play
    TreeGuardRun.restore TreeBench.pins TreeBench.tick Session.prepare Closed.run TreeGuardSession.engine.
  Section Client.
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation mem:=(X*Snapshot.store)%type.
    Local Notation turn:=(Session.request*Closed.result mem)%type.
    Context (run0:Mailbox.handler X) (x:X).
    Local Notation io:=(device g h run0).
    Local Notation load:=(prepare g h x).
    Local Notation performs:=(TreeBenchCalls.performs h Mailbox.wrap snd Session.attach io (prior g)
      (text g) (file g) (needed g) (slots g) (final g) x).
    Definition runs:=TreeBenchCalls.wired h Mailbox.wrap snd Session.attach io (prior g)
      (text g) (file g) (needed g) (slots g) (final g) x.
    Definition legal:=TreeClientCalls.legal (Y:=mem) (file g) [] (exports g).
    Inductive sequence:bool->option mem->list turn->Prop:=
    | stop first prev:(first=true -> Binary.start (file g)=None) -> sequence first prev []
    | step first prev a z tail:
        accept g first a -> performs prev a z ->
        (tail<>[] -> Session.may_continue a (Closed.status z)) ->
        sequence false (Some (Closed.state z)) tail -> sequence first prev ((a,z)::tail).
    Lemma policy first prev ts:sequence first prev ts -> legal first ts.
    Proof. induction 1;[assumption|now split]. Qed.
    Theorem physical d first prev ts:sequence first prev ts -> fair d ->
      forall i q,TreeGuardPhase.clean (board q) (TreeGuardSession.begin_at (file g) first) ->
      exists last,runs d i prev q ts last.
    Proof.
      intro L. induction L as [first prev N|first prev a z tail K E M F IH];intros D i q Q.
      - exists q. constructor.
      - pose proof (gap_ok _ _ _ _ _ _ K Q) as H.
        assert (W:Closed.run (TreePermit.limited (Handoff.private (TreeGuardSession.engine a)) io)
                    (Closed.clocks z) (load prev a) Peripheral.Idle PhysicalState.empty=Some z).
        { rewrite TreeGuardSession.private. exact E. }
        destruct (TreeBench.run io _ (gap q a) _ _ _ _ (TreeGuardSession.run a)
          (proj2 (proj2 (proj2 H))) W (D i _)) as [v [A G]].
        enough (T:exists last,runs d (S i) (Some (Closed.state z)) v tail last).
        { destruct T as [last C]. exists last. econstructor;[exact H|exact A|exact G|exact C]. }
        destruct tail.
        + exists v. constructor.
        + pose proof (proj1 G) as P. rewrite (TreeGuardSession.resume _ _ (M ltac:(discriminate))) in P.
          exact (IH D (S i) v P).
    Qed.
  End Client.
End HostedCalls.
