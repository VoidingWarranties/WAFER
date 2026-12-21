(* SPDX-License-Identifier: Apache-2.0 *)
(* Schedule both local and imported starts or exports on the
   same processor. The proof keeps the actual initial controller and
   macro state, the continuous physical log, and the host observations. *)
From WAFER Require Export HostedCalls PanelClient.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module HostedPanel.
  Local Open Scope N_scope.
  Import HostedEntry HostedGuard TreeBench TreeBenchCalls.
  Local Opaque TreeBench.tick TreeBench.pins TreeBench.play TreeGuardRun.output
    TreeGuardRun.latch Session.prepare TreeGuardSession.initialize GateDialogue.history.
  Section Client.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context {hf:eqtype.Equality.type} (g:@guest hf) (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Local Notation mem:=(X*Snapshot.store)%type.
    Local Notation turn:=(Session.request*Closed.result mem)%type.
    Context (run0:Mailbox.handler X) (initial:X).
    Local Notation io:=(device g h run0).
    Local Notation load:=(prepare g h initial).
    Local Notation legal:=(HostedCalls.legal g h).
    Local Notation seqs:=(HostedCalls.sequence g h run0 initial).
    Local Notation history:=(HostedTrace.history g h run0 initial).
    Local Notation clean:=TreeGuardPhase.clean.
    Local Notation path:=(PanelClient.path floor R h Mailbox.wrap snd Session.attach io
      (prior g) (text g) (file g) (needed g) (slots g) (final g) initial).
    Local Notation physical:=(Panel.physical floor R).
    Definition result (ts:list turn) last:=
      (exists x s,history None initial (final g) ts x s) /\
      Forall (HostedTrace.allowed h) ts /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule (file g) ts)=
        match Binary.start (file g) with Some _=>1%nat|None=>O end /\
      published last (Session.released (file g) ts).
    Definition contract q0 l0 q:=
      (forall d ts last l,TreeClientCalls.bounded d -> legal true ts ->
        path d O None q ts last l ->
        physical q0 (Panel.plus l0 l) last /\ result ts last) /\
      (forall d ts,fair d -> seqs true None ts ->
        exists last l,path d O None q ts last l /\ physical q0 (Panel.plus l0 l) last /\
          result ts last).
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Context (trap:External.reports X).
    Hypothesis A:HostedEntry.ready g.
    Hypothesis K:service g h run0 trap.
    Hypothesis M:remains run0.
    Lemma link d i prev q ts last l:TreeClientCalls.bounded d ->
      path d i prev q ts last l -> forall first,legal first ts ->
      clean (board q) (TreeGuardSession.begin_at (file g) first) ->
      forall x s,HostedTrace.before g h initial prev x s ->
      (exists y u,history prev x s ts y u) /\
      clean (board last) (Handoff.run (TreeGuardSession.prior (file g) first) (flat_map Session.action ts)).
    Proof.
      intros D T. induction T as [i prev q|i prev q a z v tail last l k P U IH];
        intros first G Q x s I.
      - split;[eexists _,_;constructor|].
        unfold TreeGuardSession.prior,TreeGuardSession.begin_at,TreeGuardEnd.begin_at,TreeGuardEnd.starts in *.
        destruct first;[rewrite (G eq_refl) in *|];exact Q.
      - destruct G as [L [Y J]].
        pose proof (PanelBus.run _ _ _ B H _ _ _ _ _ _ _ P) as W.
        pose proof (TreeBench.physical _ _ _ _ _ _ (D i _) W) as E.
        change (TreeGuardEnd.actual io (load prev a) (board (active q a)) (board v) z) in E.
        rewrite TreeBenchCalls.selected in E.
        destruct (HostedTrace.finish g h run0 initial A trap K M _ _ _ _ _ _ _ _ _ _ _ I L Q
          (TreeBenchCalls.request a q) E)
          as [[C _] [m [y [u [out [end0 [F [V [N [Z Next]]]]]]]]]].
        cbn [flat_map]. rewrite TreeGuardSession.append,(TreeGuardSession.schedule _ _ _ _ _ z L).
        enough (S0:(exists b r,history (Some (Closed.state z)) y u tail b r) /\
          clean (board last) (Handoff.run (Handoff.next (TreeGuardSession.engine a)
            (TreeGuardPhase.exit (Closed.status z))) (flat_map Session.action tail))).
        { destruct S0 as [[b [r T]] c]. split;[|exact c]. exists b,r.
          eapply HostedTrace.step;[exact F|exact V|exact N|exact Z|exact T]. }
        destruct tail.
        + inversion U;subst. split;[eexists _,_;constructor|exact C].
        + rewrite (TreeGuardSession.resume _ _ (Y ltac:(discriminate))) in C |- *.
          exact (IH false J C y u Next).
    Qed.
    Theorem correct q0 l0 q:physical q0 l0 q ->
      clean (board q) (TreeGuardEnd.begin_at (file g)) -> contract q0 l0 q.
    Proof.
      intros P Q.
      assert (F:forall d ts last l,TreeClientCalls.bounded d -> legal true ts ->
          path d O None q ts last l -> physical q0 (Panel.plus l0 l) last /\ result ts last).
      { intros d ts last l D L T.
        destruct (link _ _ _ _ _ _ _ D T true L Q _ _ (HostedTrace.start g h initial A))
          as [[x [s Y]] Z].
        destruct (HostedCalls.publication _ _ _ L) as [V U].
        split.
        - exact (Panel.join _ _ B H _ _ _ _ _ P (PanelClient.contiguous floor R h Mailbox.wrap snd
            Session.attach io (prior g) (text g) (file g) (needed g) (slots g) (final g) initial
            B H _ _ _ _ _ _ _ T)).
        - split;[now exists x,s|]. split;[exact (HostedTrace.codes _ _ _ _ _ _ _ _ _ _ Y)|].
          split;[exact U|]. intros p G. refine (TreeGuardSession.published _ _ _ _ G).
          rewrite <-V. unfold TreeGuardSession.prior,TreeGuardEnd.starts in Z.
          unfold Session.schedule. destruct (Binary.start (file g));exact Z. }
      split;[exact F|]. intros d ts G T.
      destruct (HostedCalls.physical _ _ _ _ d _ _ _ T G O q Q) as [last E].
      destruct (PanelClient.lift floor R h Mailbox.wrap snd Session.attach io
        (prior g) (text g) (file g) (needed g) (slots g) (final g) initial B H _ _ _ _ _ _ E)
        as [l W]. exists last,l. split;[exact W|].
      exact (F _ _ _ _ (TreeClientCalls.fair_pulses _ G) (HostedCalls.policy _ _ _ _ _ _ _ T) W).
    Qed.
  End Client.
End HostedPanel.
