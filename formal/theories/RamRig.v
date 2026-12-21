(* SPDX-License-Identifier: Apache-2.0 *)
(* At the actual record port the efficient RAM, the observed status
   and the frozen monitor suffice. No trace of internal RAM writes is
   required to run the supervisor. *)
From WAFER Require Export RamLink BootRam Deadline.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module RamRig.
  Local Open Scope N_scope.
  Local Opaque BootRam.start BootRam.layout BootSeed.file BootLaunch.machine
    Window.result PowerModel.circuit Sequential.tick GuardRun.restore
    GuardRun.latch GuardRun.output GateDialogue.history GuardLink.connected.
  Section Port.
    Context (xs:list N) (n:N) (ys:list N).
    Definition decide m (code:option N):=
      match code with
      | None=>Watchdog.Timeout
      | Some c=>match RamRead.decision xs n ys m c with
        | Some p=>Watchdog.Certified p
        | None=>if c=?10 then Watchdog.ProtectionFault else
                  if c=?9 then Watchdog.StackLimit else Watchdog.Disagreement end
      end.
    Definition run a ds:=Window.interval BootRam.device (BootRam.start xs n ys) (stage a) ds.
    Local Notation spec:=(Deadline.path xs n ys).
    Local Notation readout:=(Deadline.read xs n ys).
    Hypothesis X:BootMemory.blob xs.
    Hypothesis N:n<2^32.
    Hypothesis Y:BootMemory.blob ys.
    Theorem implement a ds ps u m c:spec a ds ps u m c ->
      exists t,run a ds ps u t c /\ IndexRam.models t m.
    Proof.
      intro H. exact (RamLink.reverse _ _ _ (BootRam.service xs n ys) _ _ _ _ _ _ _ H _
        (BootRam.initial _ _ _ X N Y)).
    Qed.
    Theorem reflect a ds ps u t c:run a ds ps u t c -> Forall GuardStore.bounded ds ->
      exists m,spec a ds ps u m c /\ IndexRam.models t m /\
        decide t c=Watchdog.decide xs n ys (readout a ds ps).
    Proof.
      intros H B.
      destruct (RamLink.forward _ _ _ (BootRam.service xs n ys) _ _ _ _ _ _ _ H _
        (BootRam.initial _ _ _ X N Y)) as [m [J K]].
      exists m. split;[exact J|]. split;[exact K|].
      pose proof (proj2 (Watchdog.checked_window _ _ _ X N Y a ds B _ _ _ _ J)) as A.
      unfold Deadline.read. destruct (Window.result _ _ _ _ _) as [z|].
      - destruct A as [-> [-> _]]. unfold decide,Watchdog.decide.
        rewrite (RamRead.verdict _ _ _ _ _ K). reflexivity.
      - destruct A as [-> _]. reflexivity.
    Qed.
    Theorem total a ds:Forall GuardStore.bounded ds -> exists ps u t c,run a ds ps u t c.
    Proof.
      intro B. destruct (Watchdog.total _ _ _ X N Y a ds B) as [ps [u [m [c H]]]].
      destruct (implement _ _ _ _ _ _ H) as [t [L _]]. now exists ps,u,t,c.
    Qed.
  End Port.
  Section Handoff.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h))
      (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory) (e:Claims.env)
      (xs:list N) (n:N) (ys:list N).
    Local Notation physical:=(run xs n ys).
    Local Notation readout:=(Deadline.read xs n ys).
    Local Notation check:=(decide xs n ys).
    Hypothesis valid:BenchBoot.inputs s d e xs n ys.
    Theorem candidate:GuardEnd.physical /\
      forall a ds,Forall GuardStore.bounded ds -> started a /\
      (exists ps u m c,physical a ds ps u m c) /\
      (forall ps u m c vs v t k,physical a ds ps u m c -> physical a ds vs v t k ->
        ps=vs /\ u=v /\ m=t /\ c=k) /\
      forall ps u m c,physical a ds ps u m c ->
        let w:=readout a ds ps in let end_state:=Window.advance (stage a) ps u in
        check m c=Watchdog.decide xs n ys w /\
        Watchdog.account h s d e xs n ys a ds end_state w /\
        (forall j v,nth_error xs j=Some v ->IndexRam.data m 4 (BootMemory.low+N.of_nat j)=v) /\
        (forall j v,nth_error ys j=Some v ->IndexRam.data m 4 (BootMemory.mid+N.of_nat j)=v) /\
        match w with
        | None=>c=None /\ Window.stopped end_state
        | Some z=>c=Some (Closed.status z) /\ IndexRam.models m (Closed.state z) /\
            RamRead.report m (Closed.status z)=CaptureLog.direct z /\
            BootReplay.finished xs n ys (N.of_nat (Closed.clocks z)) z /\
            loaded a ds xs n ys z end_state /\ Watchdog.evidence xs n ys z
        end.
    Proof.
      pose proof valid as [_ [_ [X [N Y]]]].
      destruct (Watchdog.candidate h x _ _ _ _ _ _ valid) as [V [_ [_ [_ [_ A]]]]].
      split;[exact V|]. intros a ds B.
      destruct (A a ds B) as [T [_ [_ F]]]. split;[exact T|].
      split;[exact (total _ _ _ X N Y _ _ B)|].
      split;[exact (Window.unique _ _ (stage a) ds)|].
      intros ps u m c H. unfold Deadline.read.
      destruct (reflect _ _ _ X N Y _ _ _ _ _ _ H B) as [r [K [G D]]].
      destruct (F _ _ _ _ K) as [[I [J _]] [L M]].
      split;[exact D|]. split;[exact L|].
      split;[intros j v W;rewrite (IndexRam.byte _ _ _ _ G);apply I;exact W|].
      split;[intros j v W;rewrite (IndexRam.byte _ _ _ _ G);apply J;exact W|].
      destruct (Window.result _ _ _ _ _) as [z|].
      - destruct M as [C [-> [_ E]]]. exact (conj C (conj G (conj (RamRead.captured _ _ G) E))).
      - exact (conj (proj1 M) (proj1 (proj2 M))).
    Qed.
  End Handoff.
End RamRig.
