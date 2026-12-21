(* SPDX-License-Identifier: Apache-2.0 *)
(* Close the feedback loop of the exact ASCII AIGER controller, including
   the initial edge from arbitrary uninitialized latches. *)
From WAFER Require Export GuardRange.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardRun.
  Local Open Scope N_scope.
  Local Opaque GuardFile.chip Aiger.simulate.
  Definition blank:frame:=fun _=>false.
  Definition pins (p q:frame) i:=if Nat.ltb i 87 then p i else q (i-87)%nat.
  Definition read p:=GuardWords.input (pins p blank).
  Definition restore q:=GuardWords.state (pins blank q).
  Lemma inputs p q:GuardWords.input (pins p q)=read p.
  Proof. reflexivity. Qed.
  Lemma regs p q:GuardWords.state (pins p q)=restore q.
  Proof. reflexivity. Qed.
  Lemma one b : vect_to_list (Bits.of_N 1 (flag b))=[b].
  Proof. destruct b;reflexivity. Qed.
  Lemma sense q:GuardRange.encoded (restore q)=map q (seq 0 180).
  Proof.
    unfold GuardRange.encoded,restore,GuardWords.state,GuardWords.serializer,GuardMode.registers.
    cbn [GuardMode.packet GuardMode.completed GuardMode.status GuardMode.mode GuardPort.header GuardPort.addr GuardPort.fetching
      GuardPort.beat GuardPort.idx GuardPort.partial GuardPort.response flat_map].
    rewrite !N2Nat.id. unfold encode. cbn [fst snd]. rewrite !one.
    unfold GuardLogic.mode,GuardLogic.status,GuardLogic.header,GuardLogic.addr,GuardLogic.partial,GuardLogic.response,GuardLogic.beat,GuardLogic.idx.
    cbn [pin num]. rewrite !Bits.of_N_to_N. reflexivity.
  Qed.
  Definition view (xs:list bool):frame:=fun i=>nth i xs false.
  Lemma take xs ys:map (view (xs++ys)) (seq 0 (length xs))=xs.
  Proof.
    induction xs as [|b xs IH];[reflexivity|].
    cbn [length seq map]. rewrite <-seq_shift,map_map. f_equal. exact IH.
  Qed.
  Definition wires q p:=Aiger.simulate GuardFile.chip (pins p q).
  Definition latch q p:=view (wires q p).
  Definition output q p:=skipn 180 (wires q p).
  Definition out b p:=flat_map encode (GuardMode.ports b p).
  Lemma equation q p:
    wires q p=GuardRange.encoded (GuardMode.tick (restore q) (read p))++out (restore q) (read p).
  Proof.
    unfold wires. rewrite GuardCheck.edge,inputs,regs. unfold GuardMode.edge.
    now rewrite flat_map_app.
  Qed.
  Theorem visible q p: output q p=out (restore q) (read p).
  Proof.
    unfold output. rewrite equation,skipn_app,GuardRange.size,Nat.sub_diag.
    rewrite skipn_all2 by now rewrite GuardRange.size. reflexivity.
  Qed.
  Lemma driven q p:
    GuardRange.encoded (restore (latch q p))=GuardRange.encoded (GuardMode.tick (restore q) (read p)).
  Proof.
    rewrite sense. unfold latch. rewrite equation.
    rewrite <-(GuardRange.size (GuardMode.tick (restore q) (read p))). apply take.
  Qed.
  Theorem reset q p: GuardMode.cold (read p)=false -> restore (latch q p)=GuardMode.reset.
  Proof.
    intro C. apply GuardRange.banks;[apply GuardRange.current|apply GuardRange.initial|].
    rewrite driven. now rewrite (proj1 (GuardMode.cold_reset _ _ C)).
  Qed.
  Definition sane q:=GuardRange.counters (GuardMode.packet (restore q)).
  Theorem feedback q p:sane q ->
    restore (latch q p)=GuardMode.tick (restore q) (read p) /\ sane (latch q p).
  Proof.
    intros C. assert (E:restore (latch q p)=GuardMode.tick (restore q) (read p)).
    { apply GuardRange.banks;[apply GuardRange.current| |apply driven].
      rewrite <-(regs p q),<-(inputs p q). apply GuardRange.clock. now rewrite regs. }
    split;[exact E|]. unfold sane. rewrite E. now apply GuardRange.packet.
  Qed.
  Definition run (q:frame) ps:=fold_left latch ps q.
  Fixpoint trace q ps:=
    match ps with []=>[]|p::ps=>output q p::trace (latch q p) ps end.
  Fixpoint reference b ps:=
    match ps with []=>[]|p::ps=>out b p::reference (GuardMode.tick b p) ps end.
  Theorem induction q ps:sane q ->
    restore (run q ps)=GuardMode.delta (restore q) (map read ps) /\
    trace q ps=reference (restore q) (map read ps) /\ sane (run q ps).
  Proof.
    revert q. induction ps as [|p ps IH];intros q C;[exact (conj eq_refl (conj eq_refl C))|].
    destruct (feedback q p C) as [A V]. destruct (IH _ V) as [B [D E]].
    cbn [map trace reference]. rewrite D,visible,A. rewrite A in B.
    split;[exact B|]. split;[reflexivity|exact E].
  Qed.
  Theorem stream q r ps:GuardMode.cold (read r)=false ->
    restore (run (latch q r) ps)=GuardMode.delta GuardMode.reset (map read ps) /\
    trace (latch q r) ps=reference GuardMode.reset (map read ps) /\ sane (run (latch q r) ps).
  Proof.
    intro C. rewrite <-(reset q r C). apply induction.
    unfold sane. rewrite (reset _ _ C). exact GuardRange.empty.
  Qed.
  Lemma status b p :
    nth 10 (out b p) false=GuardMode.active b p /\
    nth 14 (out b p) false=GuardMode.published b p /\
    nth 16 (out b p) false=GuardMode.aborted b p /\
    nth 26 (out b p) false=GuardMode.issue b p.
  Proof.
    unfold out,GuardMode.ports. cbn [flat_map]. unfold encode. cbn [fst snd].
    rewrite !one. now repeat split.
  Qed.
  Theorem publication q r ps p :
    GuardMode.cold (read r)=false -> Forall (fun a=>GuardMode.cold a=true) (map read ps) ->
    nth 14 (output (run (latch q r) ps) p) false=true ->
    let es:=GuardMode.actions GuardMode.reset (map read ps) in
    Handoff.count Handoff.sealed Handoff.Idle es=1%nat /\
    Handoff.count Handoff.loaded Handoff.Idle es=1%nat /\
    Handoff.count Handoff.commits Handoff.Idle es=1%nat /\
    (Handoff.count Handoff.starts Handoff.Idle es<=1)%nat /\
    Handoff.count Handoff.finishes Handoff.Idle es=1%nat.
  Proof.
    intros C D. rewrite visible,(proj1 (stream _ _ _ C)),(proj1 (proj2 (status _ _))).
    exact (GuardMode.history _ _ D).
  Qed.
  Theorem revoke q r ps p : GuardMode.cold (read r)=false ->
    Forall (fun a=>GuardMode.cold a=true) (map read ps) ->
    GuardMode.cold (read p)=true -> GuardMode.sealed (read p)=false ->
    let last:=run (latch q r) ps in
    GuardMode.mode (restore last)<>0 ->
    GuardMode.in_phase (restore (latch last p)) Handoff.Aborted /\
    nth 10 (output last p) false=false /\ nth 14 (output last p) false=false /\
    nth 26 (output last p) false=false.
  Proof.
    intros C D A L last Q.
    destruct (stream q r ps C) as [E [_ R0]].
    pose proof (GuardMode.generation GuardMode.reset Handoff.Idle _ eq_refl D) as K.
    rewrite <-E in K. fold last in K.
    destruct (GuardMode.revoked _ _ _ K A L ltac:(intros H;rewrite H in K;apply Q,K))
      as [B [_ [J [U V]]]].
    destruct (status (restore last) (read p)) as [T [Y [_ Z]]].
    rewrite visible,T,Y,Z,(proj1 (feedback last p R0)).
    repeat split;assumption.
  Qed.
End GuardRun.
