(* SPDX-License-Identifier: Apache-2.0 *)
(* A backing store sees only the AIGER record bus. Resolve the apparent
   request/reply loop in two evaluations of one combinational circuit.
   The complete request is independent of the supplied response. *)
From WAFER Require Export GuardPhase GuardTrace.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardStore.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.restore GuardRun.output.
  Record pulse:=Pulse {
    clk:bool; prepared:bool; ok:bool; start:bool; launch:bool; noise:GuardPort.reply_pins
  }.
  Definition wire e (w:Peripheral.lanes) r:=
    let '(tx,f,_):=w in
    GuardMode.Pins true true (prepared e) (ok e) (start e) (launch e) tx f r.
  Definition send e w r:=GuardBus.supply (clk e) (wire e w r).
  Definition drive q e w r:=GuardRun.output q (send e w r).
  Definition probe q e w:=GuardBus.request (drive q e w (noise e)).
  Definition legal (w:Peripheral.lanes):=let '(x,f,y):=w in x<256 /\ f<256 /\ f mod 4=0 /\ y=252.
  Definition bounded e:=GuardPort.word (noise e)<2^64.
  Definition connections hs:=Forall (fun a:Processor.inputs*Peripheral.lanes=>legal (snd a)) hs.
  Lemma pads b :legal (PhysicalState.observe (PhysicalState.project b)).
  Proof.
    set (w:=PhysicalState.observe (PhysicalState.project b)).
    assert (F:fst (fst w)<256 /\ snd (fst w)<256).
    { unfold w. rewrite <-(PhysicalState.sampled_outputs b GuardBus.reset). split;apply Cycle.range. }
    unfold w in *. rewrite BusStep.observe_fields in *. cbv zeta in *. cbn [fst snd] in F.
    cbn [legal]. split;[exact (proj1 F)|]. split;[exact (proj2 F)|]. split;[|reflexivity].
    apply N.Div0.mod_divides.
    match goal with |-exists _,?a*128+(?b*64+(?c*32+(?d*16+(?e*8+(?f*4+0)))))=_ =>
      exists (a*32 + b*16 + c*8 + d*4 + e*2 + f);ring end.
  Qed.
  Theorem history b ps:connections (Closed.history b ps).
  Proof.
    revert b. induction ps as [|p ps IH];intro b;[constructor|].
    rewrite Closed.head. constructor;[apply pads|apply IH].
  Qed.
  Lemma fit e w r: legal w -> GuardPort.word r<2^64 -> GuardBus.fits (wire e w r).
  Proof. destruct w as [[x f] y]. intros [V [F [D Y]]] L. exact (conj V (conj F (conj D L))). Qed.
  Lemma pins e w r: legal w -> GuardPort.word r<2^64 -> GuardRun.read (send e w r)=wire e w r.
  Proof. intros V L. apply GuardBus.connection,fit;assumption. Qed.
  Lemma live e w r: legal w -> GuardPort.word r<2^64 -> GuardPhase.ready (send e w r).
  Proof. intros V L. unfold GuardPhase.ready. rewrite pins by assumption. destruct w as [[x f] y]. reflexivity. Qed.
  Theorem independent q e w r:legal w -> bounded e -> GuardPort.word r<2^64 ->
    GuardBus.request (drive q e w r)=probe q e w.
  Proof.
    intros V N L. unfold probe,drive.
    rewrite (proj2 (GuardPhase.endpoint _ _)),(proj2 (GuardPhase.endpoint _ _)).
    rewrite (pins _ _ _ V L),(pins _ _ _ V N). destruct w as [[x f] y]. reflexivity.
  Qed.
  Definition offered t s (w:Peripheral.lanes):=let '(x,f,_):=w in
    GuardBus.Offer (GuardPort.request true (Handoff.private t) s x f) (GuardPort.header s) (GuardPort.fetching s)
       (GuardPort.addr s) (GuardPort.data s x).
  Lemma probing t s q e w : GuardPhase.executing t=true -> GuardPhase.linked q t s ->
    legal w -> bounded e -> probe q e w=offered t s w.
  Proof.
    intros E D L N. unfold probe,drive.
    pose proof (proj2 (proj2 (GuardPhase.edge _ _ _ _ D (live e w (noise e) L N) E))) as J.
    cbv zeta in J. rewrite (pins e w (noise e) L N) in J. destruct w as [[x f] y]. exact J.
  Qed.
  Definition descriptor a:=
    Peripheral.Command (clip 4 (GuardBus.header a)) (GuardBus.address a) (Peripheral.bytes (GuardBus.header a)) (GuardBus.fetch a).
  Section Store.
    Context {X:Type} (io:Peripheral.port X).
    Definition access a m n:=
      if GuardBus.valid a && GuardPort.ready n
      then GuardPort.commit io m (PhysicalState.bit 7 (GuardBus.header a)) (descriptor a) (GuardBus.write_data a) n
      else GuardPort.Effect n m [].
    Definition serve q m e w:=access (probe q e w) m (noise e).
    Definition stimulus q m e w:=send e w (GuardPort.pins (serve q m e w)).
    Definition output q m e w:=GuardRun.output q (stimulus q m e w).
    Definition back q m e w:=GuardBus.reply (output q m e w).
    Definition update q m e w:=GuardRun.latch q (stimulus q m e w).
    Definition store q m e w:=GuardPort.state (serve q m e w).
    Lemma reply_bound a m n : GuardPort.word n<2^64 -> GuardPort.word (GuardPort.pins (access a m n))<2^64.
    Proof.
      intro N. unfold access. destruct (_ && _);[|exact N].
      unfold GuardPort.commit. destruct (PhysicalState.bit 7 _).
      - destruct (Peripheral.write _ _ _ _);exact N.
      - destruct (Peripheral.read _ _ _) as [[t x]|];[apply N.mod_lt;discriminate|exact N].
    Qed.
    Theorem stable q m e w:legal w -> bounded e ->
      GuardBus.request (output q m e w)=probe q e w /\
      serve q m e w=access (GuardBus.request (output q m e w)) m (noise e) /\
      forall r,GuardPort.word r<2^64 -> r=GuardPort.pins (access (GuardBus.request (drive q e w r)) m (noise e)) ->
        r=GuardPort.pins (serve q m e w).
    Proof.
      intros L N. assert (A:GuardBus.request (output q m e w)=probe q e w).
      { apply independent;[exact L|exact N|apply reply_bound,N]. }
      split;[exact A|]. rewrite A. split;[reflexivity|].
      intros r V K. now rewrite (independent q e w r L N V) in K.
    Qed.
    Theorem transfer q m e x f y t s : GuardPhase.executing t=true -> GuardPhase.linked q t s ->
      legal (x,f,y) -> bounded e ->
      let w:=(x,f,y) in let k:=Handoff.private t in
      let n:=noise e in
      serve q m e w=GuardPort.service io true k s x f m n /\
      back q m e w=GuardPort.returned io true k s x f m n /\
      GuardPhase.linked (update q m e w) (Handoff.next t (GuardPhase.action s x f)) (GuardPort.updated io true k s x f m n).
    Proof.
      intros E D L N w k n. fold w in L.
      assert (C:serve q m e w=GuardPort.service io true k s x f m n).
      { unfold serve. rewrite (probing _ _ _ _ _ E D L N). reflexivity. }
      pose proof (reply_bound (probe q e w) m (noise e) N) as V.
      change (GuardPort.word (GuardPort.pins (serve q m e w))<2^64) in V.
      pose proof (GuardPhase.edge _ _ _ _ D (live e _ _ L V) E) as J.
      cbv zeta in J. rewrite (pins e _ _ L V) in J.
      unfold back,output,update,stimulus. rewrite C in J |- *.
      split;[reflexivity|]. exact (conj (proj1 (proj2 J)) (proj1 J)).
    Qed.
  End Store.
End GuardStore.
