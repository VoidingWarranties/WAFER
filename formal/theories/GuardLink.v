(* SPDX-License-Identifier: Apache-2.0 *)
(* Connect only pads, the checked AIGER and the parallel record port.
   Only clocks with the seal asserted belong to this interval. *)
From WAFER Require Export GuardStore.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardLink.
  Local Open Scope N_scope.
  Local Opaque GuardStore.back GuardStore.probe.
  Local Opaque GuardRun.latch GuardRun.restore GuardRun.output.
  Section Link.
    Context {X:Type} (io:Peripheral.port X).
    Fixpoint connected q m (es:list GuardStore.pulse) (hs:list (Processor.inputs*Peripheral.lanes))
        (u:frame) (a:X) (code:option N):Prop :=
      match es,hs with
      | [],[]=>q=u /\ m=a /\ code=None
      | e::es,(p,w)::hs=>
         let v:=GuardStore.update io q m e w in let b:=GuardStore.store io q m e w in
         p=GuardStore.back io q m e w /\
         if GuardPort.halted (snd (fst w)) then hs=[] /\ v=u /\ b=a /\ code=Some (fst (fst w))
         else connected v b es hs u a code
      | _,_=>False
      end.
    Local Opaque PhysicalState.observe Processor.rule_step.
    Lemma nonempty b p ps:Closed.history b (p::ps)<>[].
    Proof. rewrite Closed.head. discriminate. Qed.
    Theorem deterministic es b q m ps u a x qs v d y :
      connected q m es (Closed.history b ps) u a x ->
      connected q m es (Closed.history b qs) v d y ->
      ps=qs /\ u=v /\ a=d /\ x=y.
    Proof.
      revert b q m ps qs. induction es as [|e es IH];intros b q m [|p ps] [|r rs];
        rewrite ?Closed.head;cbn [connected];try contradiction.
      - intros [-> [-> ->]] [E [F J]]. now subst.
      - intros [E L] [F K]. rewrite <-E in F. subst r.
        destruct (GuardPort.halted _) eqn:W.
        + destruct L as [N [<- [<- ->]]],K as [O [A [B C]]].
          destruct ps;[|exfalso;exact (nonempty _ _ _ N)].
          destruct rs;[|exfalso;exact (nonempty _ _ _ O)]. now subst.
        + destruct (IH _ _ _ _ _ L K) as [-> J]. now split.
    Qed.
    Variable t:Handoff.phase.
    Definition committed u (x:N):=
      GuardPhase.clean u (Handoff.next t (GuardPhase.exit x)) /\ GuardMode.status (GuardRun.restore u)=x /\
        GuardMode.completed (GuardRun.restore u)=GuardPhase.finished t.
    Definition result u a c (out:GuardTrace.outcome X):=
      match out with
      | GuardTrace.Broken=>False
      | GuardTrace.Complete z=>c=Some (Closed.status z) /\ a=Closed.state z /\ committed u (Closed.status z)
      | GuardTrace.Open s m _ _=>c=None /\ a=m /\ GuardPhase.linked u t s
      end.
    Lemma previous s x f n events u a c out :
      result u a c (GuardTrace.before (Handoff.private t) s x f n events out)=result u a c out.
    Proof. unfold GuardTrace.before. destruct (GuardTrace.paused _ _ _ _ _),out;reflexivity. Qed.
    Lemma progress s x f n events out :
      @GuardTrace.before X (Handoff.private t) s x f n events out<>GuardTrace.Broken -> out<>GuardTrace.Broken.
    Proof. intros E ->. unfold GuardTrace.before in E. apply E. destruct (GuardTrace.paused _ _ _ _ _);reflexivity. Qed.
    Lemma quiet s x f:GuardPhase.executing t=true -> GuardPort.interrupted s x f=false -> GuardPort.halted f=false ->
      Handoff.next t (GuardPhase.action s x f)=t.
    Proof. intros E I F. unfold GuardPhase.action. rewrite I,F. destruct t;try discriminate;reflexivity. Qed.
    Hypothesis active:GuardPhase.executing t=true.
    Lemma finish q m e x f y s:
      GuardPhase.linked q t s -> GuardStore.bounded e -> GuardStore.legal (x,f,y) ->
      GuardPort.interrupted s x f=false -> GuardPort.halted f=true ->
      committed (GuardStore.update io q m e (x,f,y)) x.
    Proof.
      intros D N V I F.
      assert (W:GuardPort.word (GuardPort.pins (GuardStore.serve io q m e (x,f,y)))<2^64) by (unfold GuardStore.serve;apply GuardStore.reply_bound,N).
      pose proof (GuardPhase.retire _ _ _ _ D (GuardStore.live e _ _ V W) active) as C.
      cbv zeta in C. rewrite (GuardStore.pins e _ _ V W) in C. exact (C I F).
    Qed.
    Lemma store q m e x f y s: GuardPhase.linked q t s -> GuardStore.bounded e -> GuardStore.legal (x,f,y) ->
      GuardStore.store io q m e (x,f,y)=GuardTrace.store io (Handoff.private t) s x f m (GuardStore.noise e).
    Proof.
      intros D N V. unfold GuardStore.store,GuardTrace.store. f_equal.
      exact (proj1 (GuardStore.transfer io q m e x f y _ _ active D V N)).
    Qed.
    Theorem implement s m ds hs out:
      GuardTrace.wired io (Handoff.private t) s m ds hs out -> out<>GuardTrace.Broken ->
      GuardStore.connections hs -> forall q es, GuardPhase.linked q t s -> Forall GuardStore.bounded es -> ds=map GuardStore.noise es ->
      exists u a code,connected q m es hs u a code /\ result u a code out.
    Proof.
      intro W. induction W as [s m|s m n ns x f y E|s m n ns x f y I F|
        s m n ns x f y hs out I F K IH];intros G L q [|e es] D B J;try discriminate;try contradiction.
      - exists q,m,None. split;[now repeat split|exact (conj eq_refl (conj eq_refl D))].
      - cbn [map] in J. injection J as -> ->. inversion B as [|? ? N _];subst.
        inversion L as [|? ? V _];subst. change (GuardStore.legal (x,f,y)) in V.
        destruct (GuardStore.transfer io q m e x f y _ _ active D V N) as [_ [A _]].
        exists (GuardStore.update io q m e (x,f,y)),(GuardStore.store io q m e (x,f,y)),(Some x).
        split.
        + cbn [connected fst snd]. rewrite F. split;[symmetry;exact A|now repeat split].
        + split;[reflexivity|]. split;[exact (store _ _ _ _ _ _ _ D N V)|].
          exact (finish _ _ _ _ _ _ _ D N V I F).
      - cbn [map] in J. injection J as -> ->. inversion B as [|? ? N Q];subst.
        inversion L as [|? ? V Y];subst. change (GuardStore.legal (x,f,y)) in V.
        destruct (GuardStore.transfer io q m e x f y _ _ active D V N) as [_ [A U]].
        cbv zeta in U. rewrite (quiet s x f active I F) in U.
        destruct (IH (progress _ _ _ _ _ _ G) Y _ es U Q eq_refl)
          as [u [a [c [C Z]]]].
        exists u,a,c. split.
        + cbn [connected fst snd]. rewrite F. split;[symmetry;exact A|].
          now rewrite (store q m e x f y s D N V).
        + now rewrite previous.
    Qed.
  End Link.
End GuardLink.
