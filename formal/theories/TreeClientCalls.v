(* SPDX-License-Identifier: Apache-2.0 *)
(* Caller policy, independent of the response. The caller must ask for
   the start before exports and stop on a failed start or transport
   fault. The macro supplies the observed status and the new store. *)
From Sable Require Export TreeBenchCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeClientCalls.
  Import TreeBench TreeBenchCalls.
  Local Open Scope N_scope.
  Local Opaque TreeBench.tick TreeBench.pins TreeBench.play TreeGuardRun.output
    TreeGuardRun.latch Session.prepare TreeGuardSession.initialize.
  Definition bounded (d:timing):=forall i k,Forall TreeGuardStore.bounded (d i k).
  Lemma fair_pulses d:fair d -> bounded d.
  Proof. intros D i k. exact (proj1 (D i k)). Qed.
  Section Guest.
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
    Fixpoint legal first (ts:list turn):Prop:=match ts with
      | []=>first=true -> Binary.start b=None
      | (a,z)::rest=>Session.permitted b is es first a /\
         (rest<>[] -> Session.may_continue a (Closed.status z)) /\ legal false rest end.
    Lemma valid first prev ts:seqs first prev ts -> legal first ts.
    Proof. induction 1;[assumption|now split]. Qed.
    Theorem connect d i prev q ts last:bounded d ->
      runs d i prev q ts last -> forall first,legal first ts ->
      series first prev (board q) ts (board last).
    Proof.
      intros D R. induction R as [i prev q|i prev q a z v tail last H A G U IH];
        intros first K.
      - constructor. exact K.
      - destruct K as [P [T J]].
        pose proof (TreeBench.physical _ _ _ _ _ _ (D i _) A) as E.
        change (TreeGuardEnd.actual io (Session.prepare h pack unpack replace s xs b is vs u x prev a)
          (board (active q a)) (board v) z) in E. rewrite selected in E.
        eapply TreeGuardSession.invoke;[exact P|exact (request a q)|exact E|exact T|exact (IH false J)].
    Qed.
    Variable imports:bool.
    Local Notation active_host:=(Session.available h pack unpack replace io s xs b is vs u imports).
    Definition result ts last:=
      Session.meaning h pack unpack replace io s xs b is vs u imports x None x u ts /\
      Handoff.count Handoff.starts Handoff.Idle (Session.schedule b ts)=
        match Binary.start b with Some _=>1%nat|None=>O end /\
      published last (Session.released b ts).
    Definition contract q:=
      (forall d ts last,bounded d -> legal true ts -> runs d O None q ts last -> result ts last) /\
      (forall d ts,fair d -> seqs true None ts ->
        exists last,runs d O None q ts last /\ result ts last).
    Theorem correct q:Mvp.typing (Binary.ast b) is es ->
      Deploy.fits imports s xs b is vs -> Deploy.deployable imports s xs b is vs u ->
      active_host -> TreeGuardPhase.clean (board q) (TreeGuardEnd.begin_at b) -> contract q.
    Proof.
      intros W F D V Q.
      assert (A:forall d ts last,bounded d -> legal true ts -> runs d O None q ts last -> result ts last).
      { intros d ts last P L R.
        pose proof (connect _ _ _ _ _ _ P R true L) as E.
        destruct (TreeGuardSession.checked h pack unpack replace io s xs b is es vs u x imports
          W F D V _ _ _ Q E) as [M [K T]].
        split;[exact M|]. split;[exact K|].
        intros p Z. exact (TreeGuardSession.published _ _ _ T Z). }
      split;[exact A|]. intros d ts G R.
      destruct (TreeBenchCalls.physical h pack unpack replace io s xs b is es vs u x d _ _ _ R G O q Q)
        as [last [C _]]. exists last. split;[exact C|].
      exact (A _ _ _ (fair_pulses _ G) (valid _ _ _ R) C).
    Qed.
  End Guest.
End TreeClientCalls.
