(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export EchoCheck StationWire.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Import Bench.
Module Tagged.
  Local Open Scope N_scope.
  Local Opaque GuardRun.latch GuardRun.output GuardStore.probe GuardStore.send
    GuardBus.reply GateDialogue.history BootRam.layout BootRam.start EchoGuest.reset
    EchoGuest.device PowerModel.circuit Sequential.tick.
  Local Notation normal:=StationWire.normal.
  Definition step s k a n:=
    if GuardBus.valid a && GuardPort.ready n then
      match Runner.access s k (GuardBus.header a) (GuardBus.fetch a)
        (GuardBus.address a) (GuardBus.write_data a) with
      | Some (t,f,w)=>Some (t,GuardPort.Pins true f w)
      | None=>None end
    else Some (s,n).
  Fixpoint wired k q s (ds:list GuardStore.pulse) (hs:list (Processor.inputs*Peripheral.lanes)) u t c {struct ds}:=
    match ds,hs with
    | [],[]=>q=u /\ s=t /\ c=None
    | e::ds,(p,w)::hs=>
      match step s k (GuardStore.probe q e w) (GuardStore.noise e) with
      | None=>False
      | Some (v,r)=>
        let a:=GuardStore.send e w r in let y:=GuardRun.latch q a in
        p=GuardBus.reply (GuardRun.output q a) /\
        if GuardPort.halted (snd (fst w)) then
          hs=[] /\ y=u /\ v=t /\ c=Some (fst (fst w))
        else wired k y v ds hs u t c end
    | _,_=>False end.
  Definition trace k q s ds ps u t c:=Forall normal ds /\
    wired k (board q) s ds (GateDialogue.history PowerModel.circuit (chip q) ps) u t c.
  Section Link.
    Context {A} (io:Peripheral.port A) (wrap:A->Runner.state) (bank:N).
    Definition implements:=forall m h f i v, Runner.access (wrap m) bank h f i v=
      let '(u,x,w):=EchoPort.service io m h f i v in Some (wrap u,x,w).
    Hypothesis handler:implements.
    Lemma service m a e:normal e ->
      let n:=GuardStore.noise e in let x:=GuardStore.access io a m n in
      step (wrap m) bank a n=Some (wrap (GuardPort.state x),GuardPort.pins x).
    Proof.
      intros [_ K] n. unfold step,GuardStore.access. destruct (GuardBus.valid a && GuardPort.ready n) eqn:H;
        [|reflexivity]. apply andb_true_iff in H as [V R].
      unfold n. rewrite (K R). destruct a as [b h f i v]. cbn [GuardBus.valid] in V. subst b.
      rewrite handler. cbn [GuardBus.header GuardBus.fetch GuardBus.address GuardBus.write_data].
      pose proof (EchoPort.complete io m h f i v) as T.
      destruct (EchoPort.service _ _ _ _ _ _) as [[u x] w]. destruct T as [M [P _]].
      subst u. rewrite P. reflexivity.
    Qed.
    Theorem exact q m ds hs u t c:Forall normal ds ->
      (wired bank q (wrap m) ds hs u t c <->
       exists out,GuardLink.connected io q m ds hs u out c /\ t=wrap out).
    Proof.
      revert q m hs. induction ds as [|e ds IH];intros q m [|[p w] hs] B;
        cbn [wired GuardLink.connected].
      - split;[intros [-> [<- ->]];exists m;auto|].
        intros [out [[-> [-> ->]] ->]]. auto.
      - split;[contradiction|now intros [out [F _]]].
      - split;[contradiction|now intros [out [F _]]].
      - inversion B as [|? ? N K];subst. rewrite (service m _ e N). cbv beta iota zeta.
        destruct (GuardPort.halted _).
        + split.
          * intros [J [F [H [V T]]]]. exists (GuardStore.store io q m e w).
            exact (conj (conj J (conj F (conj H (conj eq_refl T)))) (eq_sym V)).
          * intros [out [[J [F [H [<- T]]]] W]].
            exact (conj J (conj F (conj H (conj (eq_sym W) T)))).
        + rewrite IH by exact K. split.
          * intros [J [out [L E]]]. exists out. exact (conj (conj J L) E).
          * intros [out [[J L] E]]. split;[exact J|]. exists out. exact (conj L E).
    Qed.
  End Link.
  Definition loading xs n ys m:=Runner.Hosted (EchoStation.Loading xs n ys m).
  Definition starting g m:=Runner.Hosted (EchoStation.Starting (EchoPort.configure g) m).
  Definition running g a m:=Runner.Hosted (EchoStation.Running (EchoPort.configure g) a m).
  Definition idle g m:=Runner.Hosted (EchoStation.Idle (EchoPort.configure g) m).
  Definition active g a:=match Session.key a with None=>starting g|Some _=>running g a end.
  Definition tag a:=match Session.key a with None=>1|Some _=>2 end.
  Lemma boot xs n ys:implements BootRam.device (loading xs n ys) 0.
  Proof.
    intros m h f i v. cbn [loading Runner.access EchoStation.access N.eqb].
    now destruct (EchoPort.service _ _ _ _ _ _) as [[u x] w].
  Qed.
  Lemma guest g a:implements (EchoPort.load g) (active g a) (tag a).
  Proof.
    intros m h f i v. unfold active,tag,EchoPort.load. destruct (Session.key a);
      cbn [starting running Runner.access EchoStation.access N.eqb Pos.eqb];
      now destruct (EchoPort.service _ _ _ _ _ _) as [[u x] w].
  Qed.
  Theorem record {A} io (wrap:A->Runner.state) k:implements io wrap k ->
    forall m q ds ps u t c,trace k q (wrap m) ds ps u t c <->
    Forall normal ds /\ exists out,GuardLink.connected io (board q) m ds
      (GateDialogue.history PowerModel.circuit (chip q) ps) u out c /\ t=wrap out.
  Proof.
    intros H m q ds ps u t c. unfold trace. split;intros [N W];split;try exact N;
      now apply (exact _ _ _ H _ _ _ _ _ _ _ N).
  Qed.
  Lemma wrong g a k m h f i v:k<>tag a ->
    Runner.access (active g a m) k h f i v=None.
  Proof.
    unfold active,tag. destruct (Session.key a);intro L;
      cbn [running starting Runner.access EchoStation.access];rewrite (proj2 (N.eqb_neq _ _) L);reflexivity.
  Qed.
  Lemma denied xs n ys k m h f i v:k<>0 ->
    Runner.access (loading xs n ys m) k h f i v=None.
  Proof.
    intro L. cbn [loading Runner.access EchoStation.access]. now rewrite (proj2 (N.eqb_neq _ _) L).
  Qed.
End Tagged.
