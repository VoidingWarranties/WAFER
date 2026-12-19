(* SPDX-License-Identifier: Apache-2.0 *)
(* A device may refuse a request that a more permissive implementation
   accepts. The CPU latches fault 10 on that exact beat. Any other
   completed conversation replays, including every pause and event. *)
From Sable Require Export Behavior PortExtension.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module Restriction.
  Local Open Scope N_scope.
  Local Opaque tick rule_step observe.
  Section Steps.
    Context {M:Type} (dev:port M).
    Definition productive m l s :=
      forall d,(exists n z,Closed.run dev n m l s=Some z) \/
        exists n log out r t,(d<=n)%nat /\ Path.moves dev m l s n log out r t.
    Lemma safe m l s : productive m l s ->
      enabled (observe s) && negb (Closed.valid s)=false.
    Proof.
      intros H. destruct (H 1%nat) as [[[|n] [z K]]|[n [log [out [r [t [B T]]]]]]];
        [discriminate| |].
      - cbn [Closed.run] in K. destruct (_ && _) eqn:A; [discriminate|reflexivity].
      - destruct (Fragments.uncons _ _ _ _ _ _ _ _ _ T)
          as [[E _]|[b [c [l' [m' [gs [j [qs [[A D] _]]]]]]]]];[lia|exact A].
    Qed.
    Local Opaque respond.
    Lemma step m l s b c t u fs :
      productive m l s -> respond dev m l (observe s)=Some (Drive b c t u fs) ->
      productive u t (tick s (Cycle.pads b c)).
    Proof.
      intros H V d. pose proof (safe _ _ _ H) as A.
      destruct (H (S d)) as [[[|n] [z K]]|[n [log [out [r [y [B T]]]]]]];
        [discriminate| |].
      - cbn [Closed.run] in K. rewrite A,V in K.
        destruct (Closed.run dev n _ _ _) as [w|] eqn:W;[left;eauto|discriminate].
      - destruct (Fragments.uncons _ _ _ _ _ _ _ _ _ T)
          as [[E _]|[a [g [l' [m' [gs [j [qs [[_ D] [E [_ Y]]]]]]]]]]];[lia|].
        rewrite V in D. injection D as <- <- <- <- <-.
        right. exists j,qs,out,r,y. split;[lia|exact Y].
    Qed.
  End Steps.
  Section Complete.
    Context {M:Type} (io dev:port M).
    Lemma stop m l w n : respond io m l w=Some (Stop n) ->
      l=Idle /\ respond dev m l w=Some (Stop n).
    Proof.
      destruct w as [[b f] o]. unfold respond. destruct (_ && _); [|discriminate].
      destruct l as [|h flag p|q|[|a bs]|q p];cbv zeta;[now split|..];
        unfold ack,failed,begin_read,put_byte;cbv zeta;
        repeat match goal with
        | |- context [if ?t then _ else _] =>destruct t;try discriminate
        | |- context [match read _ _ _ with _=>_ end]=>destruct (read io m q) as [[u v]|];try discriminate
        | |- context [match write _ _ _ _ with _=>_ end]=>destruct (write io m q _);try discriminate
        | |- context [match Wire.le _ ?v with _=>_ end]=>destruct (Wire.le _ v);try discriminate
        end;discriminate.
    Qed.
    Lemma latched b ps m l z :
      project b State=number Halt -> project b Status=10 ->
      Closed.conversation io m l (Closed.history b ps) z ->
      z=Closed.finish m 10.
    Proof.
      intros H K. destruct ps as [|p ps];[inversion 1|].
      rewrite Closed.head. intro V.
      inversion V as [m0 l0 w n R|m0 l0 w a c t u es hs z' R T|
          m0 l0 w p0 hs z' X _ _ T];subst.
      - pose proof (proj1 (stop _ _ _ _ R));subst l. rewrite (BusStep.status _ H),K in R.
        change (Some (@Stop M 10)=Some (Stop n)) in R. now inversion R.
      - exfalso. exact (PortExtension.stopped _ _ _ _ _ _ _ _ _ R H).
      - rewrite (BusStep.status _ H),K in X. discriminate.
    Qed.
    Hypothesis X:PortExtension.extends io dev id.
    Local Opaque respond.
    Theorem replay ps b m l z :
      productive dev m l (project b) -> Closed.status z<>10 ->
      Closed.conversation io m l (Closed.history b ps) z ->
      Closed.conversation dev m l (Closed.history b ps) z.
    Proof.
      revert b m l z. induction ps as [|p ps IH];intros b m l z Y N C.
      { change (Closed.conversation io m l [] z) in C. inversion C. }
      rewrite Closed.head in *.
      pose proof (safe _ _ _ _ Y) as A.
      inversion C as [m0 l0 w n R|m0 l0 w a c t u es hs z' R T|
          m0 l0 w p0 hs z' V J K T];subst.
      - apply Closed.Finished. exact (proj2 (stop _ _ _ _ R)).
      - destruct (PortExtension.preserves _ _ _ _ _ _ _ _ _ _ _ X R) as [Q|[W B]].
        + change (respond dev m l (observe (project b))=Some (Drive a c t u es)) in Q.
          eapply Closed.Accepted;[exact Q|]. apply IH;[|exact N|exact T].
          rewrite <-next. exact (step _ _ _ _ _ _ _ _ _ Y Q).
        + subst c. rewrite W in A. apply negb_false_iff,Closed.active_ok in A.
          destruct (fault _ (Cycle.pads a 3) A eq_refl eq_refl eq_refl) as [P U].
          rewrite next in P,U. apply (latched _ _ _ _ _ P U) in T. subst. exfalso;apply N;reflexivity.
      - rewrite V in A. apply negb_false_iff,Closed.active_ok in A.
        apply Closed.Held;[exact V|exact J|exact K|]. apply IH;[|exact N|exact T].
        now rewrite (proj1 (wait_hardware _ _ A J K)).
    Qed.
  End Complete.
  Section Program.
    Context {hf:eqtype.Equality.type} (h:host hf) {M:Type} (io:port M)
      (pack:eqtype.Equality.sort (host_state h)->Snapshot.store->M)
      (imports:bool) (p:World.program) (root:option value_type).
    Theorem runnable x st m args addr :
      Journey.service h io pack imports p root ->
      @Initial.ready hf imports p st m args addr root ->
      productive io (pack x m) Idle PhysicalState.empty.
    Proof.
      intros V W d.
      destruct (Journey.productive _ _ _ _ _ _ V d _ _ _ _ _ _ (Driver.ready h _ _ _ x _ _ _ _ W))
        as [[z [H _]]|[y [st' [out [t [ys [j [n [log [B [K _]]]]]]]]]]].
      - left. eauto.
      - right. exists n,log,(pack y out),Idle,t. auto.
    Qed.
  End Program.
  Theorem local {hf} h x p r st m args addr :
    @Initial.ready hf false p st m args addr r ->
    let io:=Driver.local_port p in
    productive io (@Driver.attach hf h x m) Idle PhysicalState.empty.
  Proof.
    intro K. exact (runnable _ _ _ _ _ _ x _ _ _ _ (Driver.local h _ _) K).
  Qed.
End Restriction.
