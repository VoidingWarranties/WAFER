(* SPDX-License-Identifier: Apache-2.0 *)
(* Actual nontermination. After 171 clocks every group of 56 clocks
   returns to the same active register file and corresponding RAM. *)
From Sable Require Export LoopEntry RepeatPath.
From Coq Require Import List NArith Bool Lia.
Import ListNotations LoopEntry.
Module Spin.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit GuardRun.latch Sequential.tick.
  Definition protect {A} (flag:bool) (device:Peripheral.port A):=
    if flag then Protection.limited false device else device.
  Definition fast flag:=protect flag (RamGuest.device candidate file).
  Definition reference flag:=protect flag io.
  Lemma buses flag:RamPort.refines IndexRam.models (fast flag) (reference flag).
  Proof. destruct flag;[apply Burst.restrict|];apply RamGuest.service. Qed.
  Definition first:=@Rapid.Frame _ start BankArray.blank 0.
  Definition advance n f:=match Rapid.replay (fast true) n f with Some t=>t|_=>first end.
  Definition head:=advance 39 first.
  Definition next:=advance 20 head.
  Lemma enter flag:Rapid.replay (fast flag) 39 first=Some head.
  Proof. destruct flag;vm_compute;reflexivity. Qed.
  Lemma repeat flag:Rapid.replay (fast flag) 20 head=Some next.
  Proof. destruct flag;vm_compute;reflexivity. Qed.
  Lemma bank:Rapid.bank next=Rapid.bank head.
  Proof. vm_compute;reflexivity. Qed.
  Lemma registers:BankArray.view (Rapid.regs next)=BankArray.view (Rapid.regs head).
  Proof.
    apply PhysicalState.same. intros r E. destruct r;vm_compute;reflexivity.
  Qed.
  Lemma costs:Rapid.elapsed head=171 /\ Rapid.elapsed next=227.
  Proof. vm_compute;now split. Qed.
  Local Notation begin_state:=(Burst.Frame start PhysicalState.empty 0).
  Local Notation middle:=(Rapid.view head).
  Local Notation finish:=(Rapid.view next).
  Theorem repeatable flag:
    RepeatPath.repeats IndexRam.models (reference flag) begin_state middle finish.
  Proof.
    destruct (Rapid.many (fast flag) 39 first head BankArray.size (enter flag)) as [H V].
    pose proof (proj2 (Rapid.many (fast flag) 20 head next H (repeat flag))) as K.
    assert (E:Rapid.view first=begin_state).
    { unfold first,Rapid.view. cbn [Rapid.regs Rapid.bank Rapid.elapsed]. now rewrite BankArray.zero. }
    rewrite E in V. split;[exact (Burst.many _ _ _ (buses flag) _ _ _ V)|].
    split;[exact (Burst.many _ _ _ (buses flag) _ _ _ K)|].
    split;[exact bank|]. split;[exact registers|].
    change (Rapid.elapsed head<Rapid.elapsed next). now rewrite (proj1 costs),(proj2 costs).
  Qed.
  Theorem iterations flag k:exists w es,IndexRam.models (Rapid.bank head) w /\
    Path.moves (reference flag) original Peripheral.Idle PhysicalState.empty
      (171+k*56)%nat es w Peripheral.Idle (BankArray.view (Rapid.regs head)).
  Proof.
    pose proof (RepeatPath.progress _ _ _ _ _ (repeatable flag) k original representation) as W.
    assert (H:RepeatPath.lead begin_state middle=171%nat /\
              RepeatPath.period middle finish=56%nat) by (vm_compute;now split).
    rewrite (proj1 H),(proj2 H) in W. exact W.
  Qed.
  Theorem productive:Restriction.productive io original Peripheral.Idle PhysicalState.empty.
  Proof.
    intros d. right. destruct (iterations false d) as [w [es [_ V]]].
    exists (171+d*56)%nat,es,w,Peripheral.Idle,(BankArray.view (Rapid.regs head)).
    split;[lia|exact V].
  Qed.
  Theorem divergent flag z:~Frontier.observed (reference flag) original
    Peripheral.Idle PhysicalState.empty z.
  Proof. exact (RepeatPath.never _ _ _ _ _ (repeatable flag) original representation z). Qed.
  Theorem active flag fuel:Closed.run (reference flag) fuel original
    Peripheral.Idle PhysicalState.empty=None.
  Proof. exact (RepeatPath.active _ _ _ _ _ (repeatable flag) original representation fuel). Qed.
  Local Notation stage v:=(BenchCalls.gap (Bench.approved v file) entry).
  Definition running v es:=
    (exists ps u m c,Window.interval io original (stage v) es ps u m c) /\
    (forall ps u m c,Window.interval io original (stage v) es ps u m c ->
      Window.expired io original (GuardSession.engine entry) (stage v) es ps u m c).
  Theorem physical q ds es:Bench.served (N.to_nat 432726) ds ->
    Forall GuardStore.bounded es ->
    GuardEnd.physical /\
    exists z v,BenchBoot.local candidate 432726 file (BenchDemo.exports candidate) q ds z v /\
      BenchCalls.interlock (Bench.approved v file) entry /\ running v es.
  Proof.
    intros B E. split;[exact GuardEnd.exact|].
    destruct (LoopEntry.sequence q ds B) as [z [v [L I]]]. exists z,v.
    split;[exact L|]. split;[exact I|].
    pose proof (proj2 (proj2 (proj2 I))) as K.
    split;[exact (Window.total io original _ (stage v) es (GuardSession.run entry) K E productive)|].
    intros ps u m c P. apply (Window.timeout _ _ _ _ _ (GuardSession.run entry) K E productive
      _ _ _ _ P).
    destruct (Window.result _ _ _ _ _) as [w|] eqn:W;[|reflexivity].
    destruct (Window.finish io original _ (stage v) es (GuardSession.run entry)
      K E productive _ _ _ _ _ P W) as [_ [_ [_ [F _]]]].
    rewrite GuardSession.private in F. pose proof (active true (Closed.clocks w)) as T.
    change (Closed.run (Protection.limited false io) (Closed.clocks w)
              original Peripheral.Idle PhysicalState.empty=None) in T. congruence.
  Qed.
End Spin.
