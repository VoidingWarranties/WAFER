(* SPDX-License-Identifier: Apache-2.0 *)
(* The second client permits arbitrary conforming hosts and existing
   import addresses. Only the admissibility of commands is required.
   Interlocks and publication are derived from the protocol. *)
From WAFER Require Export PanelBus TreeClientCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display TreeBench.
Module PanelClient.
  Import TreeBenchCalls.
  Local Open Scope N_scope.
  Local Opaque TreeBench.tick TreeBench.pins TreeBench.play TreeGuardRun.output
    TreeGuardRun.latch Session.prepare TreeGuardSession.initialize.
  Section Guest.
    Context (floor:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Context {hf:eqtype.Equality.type} (h:host hf).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Context {Y:Type} (pack:eqtype.Equality.sort (host_state h)->Snapshot.store->Y)
      (unpack:Y->Snapshot.store) (replace:Y->Snapshot.store->Y)
      (io:Peripheral.port Y) (s:store) (xs:list N) (b:Binary.file) (is es:list extern_t)
      (vs:list v_ext) (u:store) (x:eqtype.Equality.sort (host_state h)).
    Local Notation turn:=(Session.request*Closed.result Y)%type.
    Local Notation series:=(TreeGuardSession.series h pack unpack replace io s xs b is es vs u x).
    Local Notation runs:=(TreeBenchCalls.wired h pack unpack replace io s xs b is vs u x).
    Local Notation seqs:=(TreeBenchCalls.sequence h pack unpack replace io s xs b is es vs u x).
    Local Notation prepare:=(Session.prepare h pack unpack replace s xs b is vs u x).
    Local Notation legal:=(TreeClientCalls.legal (Y:=Y) b is es).
    Local Notation physical:=(Panel.physical floor R).
    Inductive path (d:timing):
      nat->option Y->state->list turn->state->Panel.log->Prop:=
    | idle i prev q:path d i prev q [] q Panel.empty
    | step i prev q a z v tail last l k:
        PanelBus.edge floor R io (prepare prev a) q a (d i (Closed.clocks z)) z v l ->
        path d (S i) (Some (Closed.state z)) v tail last k ->
        path d i prev q ((a,z)::tail) last (Panel.plus l k).
    Hypothesis B:RouteScene.read floor.
    Hypothesis H:Connectivity.interpretation R.
    Theorem contiguous d i prev q ts last l:path d i prev q ts last l -> physical q l last.
    Proof.
      intro T. induction T as [i prev q|i prev q a z v tail last l k P U IH].
      - exact (Panel.silence _ _ B H _).
      - exact (Panel.join _ _ B H _ _ _ _ _ (PanelBus.contiguous _ _ _ B H _ _ _ _ _ _ _ P) IH).
    Qed.
    Lemma lift d i prev q ts last:runs d i prev q ts last ->
      exists l,path d i prev q ts last l.
    Proof.
      intros T. induction T as [i prev q|i prev q a z v tail last K P G U IH].
      - exists Panel.empty. constructor.
      - destruct (PanelBus.make floor R io B H _ q a _ _ _ K P) as [l L].
        destruct IH as [k O]. exists (Panel.plus l k).
        exact (step _ _ _ _ _ _ _ _ _ _ _ L O).
    Qed.
    Theorem connect d i prev q ts last l:TreeClientCalls.bounded d ->
      path d i prev q ts last l -> forall first,legal first ts ->
      series first prev (board q) ts (board last).
    Proof.
      intros D T. induction T as [i prev q|i prev q a z v tail last l k P U IH];intros first K.
      - constructor. exact K.
      - destruct K as [L [A J]].
        pose proof (PanelBus.run _ _ _ B H _ _ _ _ _ _ _ P) as W.
        pose proof (TreeBench.physical _ _ _ _ _ _ (D i _) W) as E.
        change (TreeGuardEnd.actual io (prepare prev a) (board (active q a)) (board v) z) in E.
        rewrite selected in E. eapply TreeGuardSession.invoke;
          [exact L|exact (request a q)|exact E|exact A|exact (IH false J)].
    Qed.
    Variable imports:bool.
    Local Notation result:=(TreeClientCalls.result h pack unpack replace io s xs b is vs u x imports).
    Definition contract q0 l0 q:=
      (forall d ts last l,TreeClientCalls.bounded d -> legal true ts ->
        path d O None q ts last l ->
        physical q0 (Panel.plus l0 l) last /\ result ts last) /\
      (forall d ts,fair d -> seqs true None ts ->
        exists last l,path d O None q ts last l /\ physical q0 (Panel.plus l0 l) last /\
          result ts last).
    Theorem correct q0 l0 q:physical q0 l0 q ->
      Mvp.typing (Binary.ast b) is es ->
      Deploy.fits imports s xs b is vs -> Deploy.deployable imports s xs b is vs u ->
      Session.available h pack unpack replace io s xs b is vs u imports ->
      TreeGuardPhase.clean (board q) (TreeGuardEnd.begin_at b) -> contract q0 l0 q.
    Proof.
      intros I W F D V Q.
      assert (A:forall d ts last l,TreeClientCalls.bounded d -> legal true ts ->
          path d O None q ts last l -> physical q0 (Panel.plus l0 l) last /\ result ts last).
      { intros d ts last l P L T.
        pose proof (connect _ _ _ _ _ _ _ P T true L) as E.
        destruct (TreeGuardSession.checked h pack unpack replace io s xs b is es vs u x imports
          W F D V _ _ _ Q E) as [M [K C]].
        split;[exact (Panel.join _ _ B H _ _ _ _ _ I (contiguous _ _ _ _ _ _ _ T))|].
        split;[exact M|]. split;[exact K|].
        intros p Z. exact (TreeGuardSession.published _ _ _ C Z). }
      split;[exact A|]. intros d ts G T.
      destruct (TreeBenchCalls.physical h pack unpack replace io s xs b is es vs u x d _ _ _ T G O q Q)
        as [last [E _]]. destruct (lift _ _ _ _ _ _ E) as [l P]. exists last,l.
      exact (conj P (A _ _ _ _ (TreeClientCalls.fair_pulses _ G)
        (TreeClientCalls.valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) P)).
    Qed.
  End Guest.
End PanelClient.
