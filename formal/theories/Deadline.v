(* SPDX-License-Identifier: Apache-2.0 *)
(* Two-sided clock bounds. A grant at clock n implies the same
   grant in any longer window. Every shorter schedule must time out. *)
From WAFER Require Export Watchdog BootEncoding.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Bench.
Module Deadline.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file BootLaunch.machine
    PowerModel.circuit Sequential.tick GuardRun.restore GuardRun.latch GuardRun.output
    GateDialogue.history Window.result PhysicalState.empty.
  Lemma same {Y} (io:Peripheral.port Y) i j m l s (z w:Closed.result Y):
    Closed.run io i m l s=Some z -> Closed.run io j m l s=Some w -> z=w.
  Proof.
    intros A B. destruct (Window.fuel _ _ _ _ _ _ A) as [K M].
    destruct (Window.fuel _ _ _ _ _ _ B) as [G D].
    pose proof (M (i+j)%nat ltac:(lia)). pose proof (D (i+j)%nat ltac:(lia)). congruence.
  Qed.
  Section Windowed.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation device:=(port xs n ys).
    Local Notation m:=(input xs n ys).
    Definition path a ds:=Window.interval device m (stage a) ds.
    Definition read a ds:=Window.result device m (stage a) ds.
    Hypothesis X:BootMemory.blob xs.
    Hypothesis N0:n<2^32.
    Hypothesis Y:BootMemory.blob ys.
    Theorem deterministic a ds ps u r c z:Forall GuardStore.bounded ds ->
      path a ds ps u r c -> read a ds ps=Some z ->
      forall b es vs v t d w,Forall GuardStore.bounded es ->
      path b es vs v t d -> read b es vs=Some w -> z=w.
    Proof.
      intros B H J b es vs v t d w E G P.
      pose proof (proj2 (Watchdog.checked_window _ _ _ X N0 Y _ _ B _ _ _ _ H)) as A.
      pose proof (proj2 (Watchdog.checked_window _ _ _ X N0 Y _ _ E _ _ _ _ G)) as K.
      unfold read in J,P. rewrite J in A. rewrite P in K.
      destruct A as [_ [_ [_ [[U _] _]]]],K as [_ [_ [_ [[V _] _]]]].
      exact (same _ _ _ _ _ _ _ _ U V).
    Qed.
    Theorem cut a ds ps u r c j z:Forall GuardStore.bounded ds ->
      path a ds ps u r c -> BootReplay.finished xs n ys j z ->
      ((N.of_nat (length ds)<j) ->
          read a ds ps=None /\ c=None /\ Window.stopped (Window.advance (stage a) ps u)) /\
      ((j<=N.of_nat (Window.slots ds)) ->
          read a ds ps=Some z /\ c=Some (Closed.status z) /\ r=Closed.state z).
    Proof.
      intros B H [T F].
      pose proof (proj2 (Watchdog.checked_window _ _ _ X N0 Y _ _ B _ _ _ _ H)) as A.
      unfold read. split.
      - intro K. destruct (Window.result _ _ _ _ _) as [w|].
        + destruct A as [_ [_ [L [[U _] _]]]].
          pose proof (same _ _ _ _ _ _ _ _ U T). subst w. lia.
        + exact (conj eq_refl (conj (proj1 A) (proj1 (proj2 A)))).
      - intro K. pose proof (Window.enough _ _ Handoff.Boot (stage a) ds eq_refl
          (Watchdog.booted a) B _ _ _ _ _ _ H T ltac:(lia)) as D.
        rewrite D in A. exact (conj D (conj (proj1 A) (proj1 (proj2 A)))).
    Qed.
    Definition boundary k:=
      forall a i,let ds:=steady i in (exists ps u r c,path a ds ps u r c) /\
        forall ps u r c,path a ds ps u r c ->
          let w:=read a ds ps in let final:=Window.advance (stage a) ps u in
          if N.of_nat i<?k then
            Watchdog.decide xs n ys w=Watchdog.Timeout /\ c=None /\ Window.stopped final
          else exists z b is es us,w=Some z /\ c=Some 0 /\ r=Closed.state z /\
            N.of_nat (Closed.clocks z)=k /\ loaded a ds xs n ys z final /\
            Watchdog.decide xs n ys w=Watchdog.Certified (Compact.Prepared b is es us).
    Theorem threshold k:BootReplay.delivered xs n ys k 1 -> boundary k.
    Proof.
      intro J. destruct (BootReplay.prepared _ _ _ _ J) as [z [F [b [is [es [us W]]]]]].
      intros a i ds. pose proof (proj1 (available i)) as B.
      split;[exact (Watchdog.total _ _ _ X N0 Y a ds B)|]. intros ps u r c H w final.
      destruct (cut a ds ps u r c k z B H F) as [A D].
      assert (L:length ds=i) by (unfold ds,steady;apply repeat_length).
      destruct (N.ltb_spec (N.of_nat i) k).
      - destruct (A ltac:(lia)) as [K G]. unfold w. rewrite K. exact (conj eq_refl G).
      - destruct (D ltac:(unfold ds;rewrite <-(Window.always i);unfold steady;rewrite repeat_length;lia)) as [K [U T]].
        pose proof (proj2 (Watchdog.checked_window _ _ _ X N0 Y a ds B _ _ _ _ H)) as G.
        unfold read in K. rewrite K in G. destruct G as [_ [_ [_ [_ [Q _]]]]].
        assert (P:Closed.status z=0).
        { apply CaptureLog.exact in W as [e [_ C]]. apply Receipt.certifies in C as [_ M]. exact (proj1 M). }
        rewrite P in U. exists z,b,is,es,us.
        split;[exact K|]. split;[exact U|]. split;[exact T|]. split;[exact (proj2 F)|]. split;[exact Q|].
        apply Watchdog.certified. exists z. exact (conj K W).
    Qed.
  End Windowed.
  Theorem empty:boundary Binary.preamble 0 [] 62297.
  Proof.
    apply threshold;[apply BootReplay.small;reflexivity|reflexivity|apply BootReplay.small;reflexivity|exact BootEncoding.header].
  Qed.
End Deadline.
