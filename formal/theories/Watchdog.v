(* SPDX-License-Identifier: Apache-2.0 *)
(* A supervisor can always stop. It may claim a Wasm outcome only if
   both the actual bytecode and the independent checker justify it. *)
From WAFER Require Export Window BenchCalls.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Import Bench.
Module Watchdog.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file BootLaunch.machine Publication.verdict
    BootLaunch.loaded BootSource.store PowerModel.circuit Sequential.tick
    GuardRun.restore GuardRun.latch GuardRun.output Window.result GateDialogue.history.
  Local Notation boot:=BootSeed.file.
  Local Notation final:=(Closed.result Snapshot.store).
  Inductive outcome:=
    | Timeout | ProtectionFault | StackLimit | Disagreement
    | Certified (p:Compact.prediction).
  Section Policy.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation verdict:=(Publication.verdict xs n ys).
    Definition decide (w:option final):=match w with
      | None=>Timeout
      | Some z=>match verdict z with
        | Some p=>Certified p
        | None=>if Closed.status z=?10 then ProtectionFault else
                  if Closed.status z=?9 then StackLimit else Disagreement
        end end.
    Lemma certified w p:decide w=Certified p <-> exists z,w=Some z /\ verdict z=Some p.
    Proof.
      split.
      - unfold decide. destruct w as [z|];[|intro F;inversion F].
        destruct (verdict z) eqn:D;[intro H;injection H as <-;exists z;exact (conj eq_refl D)|].
        destruct (Closed.status z=?10),(Closed.status z=?9);discriminate.
      - intros [z [-> E]]. unfold decide. now rewrite E.
    Qed.
    Definition saved a:=
      (forall j v,nth_error xs j=Some v ->
        Snapshot.data a 4 (BootMemory.low+N.of_nat j)=v) /\
      (forall j v,nth_error ys j=Some v ->
        Snapshot.data a 4 (BootMemory.mid+N.of_nat j)=v) /\
      Protection.frame (input xs n ys) a.
    Hypothesis X:BootMemory.blob xs.
    Hypothesis N:n<2^32.
    Hypothesis Y:BootMemory.blob ys.
    Lemma active:Restriction.productive (port xs n ys) (input xs n ys) Peripheral.Idle PhysicalState.empty.
    Proof.
      exact (Restriction.local ClosedSource.E.host_instance tt _ _ _ _ _ _
        (BootLaunch.ready _ _ _ _ (checked xs n ys X N Y))).
    Qed.
    Lemma safe a:Protection.frame (input xs n ys) a -> saved a.
    Proof.
      intros G. destruct (checked xs n ys X N Y) as [_ A B _]. pose proof (proj1 X) as X0. pose proof (proj1 Y) as Y0.
      unfold input,BootReplay.launch in G. split;[|split;[|exact G]];
        eapply Protection.snapshot;try exact G;try exact A;try exact B;
        unfold BootMemory.low,BootMemory.mid,BootMemory.limit,Declarations.len,
          Protection.low,Protection.limit in *;lia.
    Qed.
    Local Notation cpu:=(BootReplay.launch xs n ys).
    Local Notation io:=(port xs n ys).
    Local Notation m:=(input xs n ys).
    Definition permitted z:=Publication.observed boot xs n ys z.
    Definition refused z:=FailStop.refused io true m Peripheral.Idle PhysicalState.empty z.
    Definition evidence (z:final):=
      if Closed.status z=?10 then refused z else
      permitted z /\
      if Closed.status z=?9 then Runtime.capacity cpu m PhysicalState.empty (Closed.clocks z)
      else Closed.status z<=7.
    Lemma codes z:permitted z ->
      Closed.status z<=7 \/ (Closed.status z=9 /\ Runtime.capacity cpu m PhysicalState.empty (Closed.clocks z)).
    Proof. intros [last [_ [[K _]|[[K _]|K]]]];[left;lia|left;lia|now right]. Qed.
    Lemma classified z:GuardSystem.cycle io true m z -> evidence z.
    Proof.
      intro H. unfold evidence. destruct (N.eqb_spec (Closed.status z) 10) as [A|A].
      - destruct (GuardSystem.reason _ _ _ _ active H) as [K|F];[|exact F].
        pose proof (BootLaunch.ready _ _ _ _ (checked _ _ _ X N Y)) as R.
        destruct (Journey.complete _ _ _ _ _ _ _ _ _ _ _ _ _
          (Driver.local ClosedSource.E.host_instance _ _)
          (Driver.ready ClosedSource.E.host_instance _ _ _ tt _ _ _ _ R) K)
          as [_ [y [u [out [last [_ [_ [_ [M _]]]]]]]]].
        destruct M as [[J _]|[[J _]|[[J _]|[_ [J _]]]]];try discriminate;lia.
      - pose proof (GateBoot.valid _ _ _ _ _ (checked _ _ _ X N Y)
          (GuardSystem.implements _ _ _ _ (GuardSystem.connection _ _ _ active) H) A) as F.
        split;[exact F|]. destruct (codes _ F) as [K|[K V]];destruct (N.eqb_spec (Closed.status z) 9);
          try lia;assumption.
    Qed.
    Context (a:state) (ds:list GuardStore.pulse).
    Local Notation stage0:=(stage a).
    Local Notation interval:=(Window.interval io m stage0 ds).
    Local Notation result:=(Window.result io m stage0 ds).
    Local Notation final_state:=(Window.advance stage0).
    Hypothesis bounded:Forall GuardStore.bounded ds.
    Lemma booted:GuardPhase.clean (board (armed a)) Handoff.Boot.
    Proof. exact (proj2 (proj2 (proj2 (proj2 (Bench.boot a))))). Qed.
    Theorem total:exists ps u r c,interval ps u r c.
    Proof. exact (Window.total io m Handoff.Boot stage0 ds eq_refl booted bounded active). Qed.
    Definition reached ps u r c z:=
      c=Some (Closed.status z) /\ r=Closed.state z /\
      (Closed.clocks z<=length ds)%nat /\
      BootReplay.finished xs n ys (N.of_nat (Closed.clocks z)) z /\
      loaded a ds xs n ys z (final_state ps u) /\ evidence z.
    Theorem checked_window ps u r c:interval ps u r c ->
      saved r /\
      match result ps with
      | None=>Window.expired io m Handoff.Boot stage0 ds ps u r c
      | Some z=>reached ps u r c z
      end.
    Proof.
      intro H. destruct (result ps) as [z|] eqn:T.
      - destruct (Window.finish io m Handoff.Boot stage0 ds eq_refl booted bounded active _ _ _ _ _ H T)
          as [C [-> [K [R [P V]]]]].
        assert (L:loaded a ds xs n ys z (final_state ps u)) by exact (conj (Bench.boot a) (conj P V)).
        pose proof (proj1 (GuardEnd.finish _ _ _ Handoff.Boot eq_refl booted active _ _
          (actual _ _ _ _ _ _ _ bounded L))) as J.
        split.
        + exact (GateBoot.inputs _ _ _ _ _ X Y (checked _ _ _ X N Y)
            (GuardSystem.implements _ _ _ _ (GuardSystem.connection _ _ _ active) J)).
        + split;[exact C|]. split;[reflexivity|]. split;[exact K|]. split.
          * split;[rewrite Nat2N.id;exact R|reflexivity].
          * exact (conj L (classified _ J)).
      - pose proof (Window.timeout io m Handoff.Boot stage0 ds eq_refl booted bounded active _ _ _ _ H T) as V.
        split;[|exact V]. destruct V as [_ [_ [_ [_ [f [l [k [log [_ [_ [_ P]]]]]]]]]]].
        apply safe. exact (Protection.prefix _ _ _ _ _ _ _ _ _ P).
    Qed.
  End Policy.
  Section Agreement.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h))
      (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory) (e:Claims.env)
      (xs:list N) (n:N) (ys:list N).
    Local Notation verdict:=(Publication.verdict xs n ys).
    Local Notation expected:=(Compact.predict e Receipt.cap xs).
    Local Notation check:=(decide xs n ys).
    Local Notation commit:=(Publication.commit s d xs n ys).
    Definition actualized (w:option final):=match w with
      | Some z=>commit z
      | None=>s end.
    Definition blocked u:=held u Deny /\ GuardPhase.clean (board (Bench.refused u)) Handoff.Aborted /\
        published (Bench.refused u) false.
    Definition account a ds u (w:option final):=
      let q:=actualized w in
      match w with
      | None=>q=s /\ Window.stopped u
      | Some z=>let k:=N.of_nat (Closed.clocks z) in
        match check w with
        | Timeout=>False
        | ProtectionFault=>q=s /\ blocked u /\ refused xs n ys z
        | StackLimit=>q=s /\ blocked u /\
          Runtime.capacity (BootReplay.launch xs n ys) (input xs n ys) PhysicalState.empty (Closed.clocks z)
        | Disagreement=>q=s /\ blocked u /\ permitted xs n ys z /\ Closed.status z<=7 /\
          ~Receipt.agrees xs (CaptureLog.direct z) expected
        | Certified p=>expected=p /\ Receipt.agrees xs (CaptureLog.direct z) p /\
          match p with
          | Compact.Rejected r=>q=s /\ blocked u /\ BenchBoot.denied h s d xs n ys k r a ds
          | Compact.Prepared b is es us=>exists vs,
             BenchBoot.issued h s d e xs n ys k b is es us a ds z u vs
          end
        end
      end.
    Hypothesis valid:BenchBoot.inputs s d e xs n ys.
    Lemma policy a ds u z:Forall GuardStore.bounded ds ->
      BootReplay.finished xs n ys (N.of_nat (Closed.clocks z)) z ->
      loaded a ds xs n ys z u -> evidence xs n ys z ->
      account a ds u (Some z).
    Proof.
      intros B R L F. destruct valid as [C [Q [X [N Y]]]].
      assert (D:blocked u) by exact (denial _ _ _ _ _ _ _ L).
      unfold account,decide. destruct (verdict z) as [p|] eqn:T.
      - split;[exact (proj1 (proj1 (Publication.exact _ _ _ _ _ _ C) T))|].
        split;[exact (proj2 (proj1 (Publication.exact _ _ _ _ _ _ C) T))|].
        destruct (semantics _ _ _ _ _ _ _ _ X Y (checked _ _ _ X N Y) B L T) as [S1 V].
        assert (M:BenchBoot.complete xs n ys (N.of_nat (Closed.clocks z)) p a ds z u)
          by exact (conj GuardEnd.exact (conj R (conj L (conj S1 (conj V T))))).
        destruct p as [r|b is es us].
        + destruct (Publication.rejected h x _ _ _ _ _ _ C Q _ _ r V T) as [A [I [_ G]]].
          split;[exact G|]. split;[exact D|]. exists z,u. exact (conj M (conj A (conj I (conj G D)))).
        + destruct (Publication.prepared h x _ _ _ _ _ _ C Q _ _ _ _ _ _ V T)
            as [A [_ [_ [vs W]]]].
          exists vs. split;[exact M|]. split;[exact A|]. split;[exact W|].
          exact (GuardEnd.accept _ _ _ _ _ _ _ _ _ _ _ C T (proj2 (proj2 L)) (allowed u b)).
      - assert (U:commit z=s) by (apply Publication.rollback;rewrite T;discriminate).
        unfold evidence in F. destruct (Closed.status z=?10);[exact (conj U (conj D F))|].
        destruct F as [P G]. destruct (Closed.status z=?9);[exact (conj U (conj D G))|].
        refine (conj U (conj D (conj P (conj G _)))).
        intro W. pose proof (proj2 (Publication.exact xs n ys z e expected C) (conj eq_refl W)). congruence.
    Qed.
    Theorem candidate:
      GuardEnd.physical /\ (exists ts,BootSource.checked boot ts) /\
      BootLaunch.launched boot xs n ys /\ Compact.exact s d e Receipt.cap xs expected /\
      Install.spec h s d Receipt.cap xs (Install.run s d Receipt.cap xs) /\
      forall a ds,Forall GuardStore.bounded ds ->
      let step:=Window.interval (port xs n ys) (input xs n ys) (stage a) ds in
      let read:=Window.result (port xs n ys) (input xs n ys) (stage a) ds in
      started a /\ (exists ps u r c,step ps u r c) /\
      (forall ps u r c vs v t k,step ps u r c -> step vs v t k ->
        ps=vs /\ u=v /\ r=t /\ c=k) /\
      forall ps u r c,step ps u r c ->
        saved xs n ys r /\
        account a ds (Window.advance (stage a) ps u) (read ps) /\
        match read ps with
        | Some z=>reached xs n ys a ds ps u r c z
        | None=>Window.expired (port xs n ys) (input xs n ys) Handoff.Boot (stage a) ds ps u r c
        end.
    Proof.
      pose proof valid as [_ [Q [X [N Y]]]].
      split;[exact GuardEnd.exact|]. split;[exact BootSeed.verified|].
      split;[exact (checked _ _ _ X N Y)|]. split;[exact (Compact.predicts _ _ _ Q _ _)|].
      split;[exact (Install.sound h x _ _ _ _)|]. intros a ds B step read.
      split;[exact (Bench.boot a)|]. split;[exact (total _ _ _ X N Y a ds B)|].
      split;[exact (Window.unique (port xs n ys) (input xs n ys) (stage a) ds)|].
      intros ps u r c H. destruct (checked_window _ _ _ X N Y a ds B _ _ _ _ H) as [A V].
      split;[exact A|]. split;[|exact V]. unfold read.
      destruct (Window.result _ _ _ _ _) as [z|].
      - destruct V as [_ [_ [_ [R [L F]]]]]. exact (policy _ _ _ _ B R L F).
      - exact (conj eq_refl (proj1 (proj2 V))).
    Qed.
    Theorem identifies w:check w=Certified expected <->
      exists z,w=Some z /\ Receipt.agrees xs (CaptureLog.direct z) expected.
    Proof.
      rewrite certified. split;intros [z [E H]];exists z;split;[exact E| |exact E|].
      - exact (proj2 (proj1 (Publication.exact _ _ _ _ _ _ (proj1 valid)) H)).
      - exact (proj2 (Publication.exact _ _ _ _ _ _ (proj1 valid)) (conj eq_refl H)).
    Qed.
  End Agreement.
End Watchdog.
