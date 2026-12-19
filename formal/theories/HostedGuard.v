(* SPDX-License-Identifier: Apache-2.0 *)
(* A general mailbox can change host state and shared objects.
   The returned sparse image must respect the private slot ranges.
   The monitor checks memory bounds before allowing new reads. *)
From Sable Require Export HostedState GuestImage.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module HostedGuard.
  Local Open Scope N_scope.
  Import HostedEntry GuestAccess.
  Definition remains {X} (run:Mailbox.handler X):=
    forall x m j lo hi y t v,scoped m -> run x m j lo hi=Some (y,t,v) -> scoped t.
  Definition safe {X} (p:X*Snapshot.store):=intact (snd p).
  Section Device.
    Context {hf:eqtype.Equality.type} (g:@guest hf).
    Definition previous {Y:Type} (p:option (Y*Snapshot.store)):=
      match p with None=>True|Some z=>scoped (snd z) end.
    Lemma count a:ready g -> valid g a -> N.of_nat (length (Session.args a))<65536.
    Proof.
      intros R T. pose proof (Descriptors.args _ _ _ _ (Deploy.addresses _ _ _ _ _ _ (fits _ R))) as K.
      change (Forall Descriptors.short (tc_func_t (types g))) in K.
      pose proof (proj1 (Forall_forall _ _) K _ (nth_error_In _ _ T)) as H.
      change (N.of_nat (length (map typeof (Session.args a)))<65536) in H.
      now rewrite map_length in H.
    Qed.
    Context (h:host hf).
    Local Notation X:=(eqtype.Equality.sort (host_state h)).
    Definition prepare:=Session.prepare h Mailbox.wrap snd Session.attach
      (prior g) (text g) (file g) (needed g) (slots g) (final g).
    Lemma scope x a prev:ready g -> valid g a -> previous prev ->
      scoped (snd (prepare x prev a)).
    Proof.
      intros R T K. pose proof (count _ R T) as L. destruct prev as [m|].
      - apply put;[cbn [slot];lia|]. apply GuestImage.args;[exact K|rewrite map_length;lia].
      - apply GuestImage.pack. exact L.
    Qed.
    Context (run:Mailbox.handler X).
    Definition device:=Session.external (text g) (file g) (needed g) run.
    Definition service trap:=forall a,valid g a -> External.contract h (cpu g a) run trap.
    Local Opaque Snapshot.fetch Snapshot.change.
    Theorem discipline:ready g -> remains run -> disciplined device safe.
    Proof.
      intros R K. constructor.
      - constructor.
        + intros [x m] q u v B.
          cbn [device Session.external Mailbox.external Snapshot.closed Peripheral.read fst snd].
          destruct (Snapshot.fetch _ _ _);[|discriminate]. intro E. injection E as <- _. exact B.
        + intros [x m] q v u [L B].
          cbn [device Session.external Mailbox.external Snapshot.closed Peripheral.write fst snd] in *.
          destruct (Snapshot.change _ _ _ _) as [out|] eqn:Y.
          * intro E. injection E as <-.
            exact (conj (commits _ _ _ _ _ L Y) (BoundedPort.change _ _ _ _ _ B Y)).
          * unfold Mailbox.service. destruct (_ && _);[|discriminate].
            unfold BoundedPort.monitor. destruct (run _ _ _ _ _) as [[[y t] w]|] eqn:G;[|discriminate].
            destruct (BoundedPort.valid t) eqn:H;[|discriminate]. intro E. injection E as <-.
            split;cbn [Mailbox.wrap snd Mailbox.reply].
            -- apply put;[exact I|eapply K;[exact L|exact G]].
            -- eapply BoundedPort.same;[exact (proj1 (BoundedPort.accepts _) H)|].
               apply Snapshot.distinct. lia.
      - intros [x m] q u v V H.
        cbn [device Session.external Mailbox.external Snapshot.closed Peripheral.read fst snd].
        destruct (Snapshot.fetch _ _ _) as [w|] eqn:E;[|discriminate].
        intros _. pose proof (Deploy.code _ _ _ _ _ _ (fits _ R)) as J.
        exact (accepted_read _ _ _ _ (N.lt_le_incl _ _ J) V H E).
      - intros [x m] q v u V H.
        cbn [device Session.external Mailbox.external Snapshot.closed Peripheral.write fst snd].
        destruct (Snapshot.change _ _ _ _) as [out|] eqn:Y.
        + intros _. exact (proj1 (accepted_write _ _ _ _ _ V H Y)).
        + unfold Mailbox.service. destruct (_ && _) eqn:J;[|discriminate].
          rewrite andb_true_iff,N.eqb_eq,Nat.eqb_eq in J. destruct J as [A F].
          unfold Protection.allowed. now rewrite A,F.
    Qed.
    Definition dialogue m z:=exists ps,Closed.conversation device m Peripheral.Idle
      (Closed.history Sequential.cleared ps) z.
    Local Opaque PowerModel.circuit Sequential.tick PhysicalState.project.
    Theorem complete m z:ready g -> remains run -> safe m ->
      Invocation.cycle device m z -> safe (Closed.state z) /\ dialogue m z.
    Proof.
      intros R D K [q [rst [ps [Z V]]]]. unfold GateBoot.pins,SiliconExecution.pins in V.
      rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge Z) in V.
      pose proof (discipline R D) as A.
      assert (S:HeadShape.safe (PhysicalState.project Sequential.cleared))
        by (rewrite GateDialogue.cold;exact HeadShape.reset).
      pose proof (trace _ _ A ps Sequential.cleared m Peripheral.Idle z K I S V) as W.
      split;[|now exists ps]. exact (BoundedPort.complete _ _ _ _ _ _ (stable _ _ A) K W).
    Qed.
  End Device.
End HostedGuard.
