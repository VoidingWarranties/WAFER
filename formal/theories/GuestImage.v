(* SPDX-License-Identifier: Apache-2.0 *)
(* Establish the firewall's image invariant from the actual installed
   rows, and show that argument replacement respects the same limits. *)
From WAFER Require Export GuestAccess EchoReady.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module GuestImage.
  Import GuestAccess HostModule EchoChoice.
  Local Open Scope N_scope.
  Lemma vector t a vs m:scoped m -> (forall i,slot t i) ->
    scoped (Rows.vector t a vs m).
  Proof.
    intros H K. revert a. induction vs as [|v vs IH];intro a;[exact H|].
    apply put;[apply K|apply IH].
  Qed.
  Lemma labels bs m:scoped m -> scoped (Rows.labels bs m).
  Proof.
    intro H. induction bs as [|[[a b] c] bs IH];[exact H|].
    apply put;[exact I|exact IH].
  Qed.
  Lemma sparse a vs:scoped (Rows.sparse a vs).
  Proof.
    revert a. induction vs as [|v vs IH];intro a;[apply empty|].
    cbn [Rows.sparse]. destruct (v=?0);[apply IH|apply put;[exact I|apply IH]].
  Qed.
  Lemma args xs m a:scoped m -> a+N.of_nat (length xs)<=65535 ->
    scoped (Rows.vector 2 a xs m).
  Proof.
    intro H. revert a. induction xs as [|x xs IH];intros a L;[exact H|].
    cbn [length] in L. rewrite Nat2N.inj_succ in L.
    apply put;[cbn [slot];lia|apply IH;lia].
  Qed.
  Theorem pack b:N.of_nat (length (Rows.arguments b))<65536 -> scoped (Rows.pack b).
  Proof.
    intro L. unfold Rows.pack. do 2 (apply put;[cbn [slot];lia|]).
    apply args;[|rewrite map_length;lia].
    do 5 (apply vector;[|intro;exact I]). apply labels,sparse.
  Qed.
  Lemma count g a:HostModule.ready g -> signature g a -> N.of_nat (length (Session.args a))<65536.
  Proof.
    intros R T. pose proof (Descriptors.args _ _ _ _ (Deploy.addresses _ _ _ _ _ _ (fits _ R))) as K.
    change (Forall Descriptors.short (types g)) in K.
    pose proof (proj1 (Forall_forall _ _) K _ (nth_error_In _ _ T)) as H.
    change (N.of_nat (length (map typeof (Session.args a)))<65536) in H.
    now rewrite map_length in H.
  Qed.
  Definition permits (prev:option EchoRam.model):=match prev with
    | Some m=>scoped (snd m)
    | None=>True end.
  Lemma prepare g a prev:HostModule.ready g -> signature g a -> permits prev ->
    scoped (snd (EchoGuest.prepare g prev a)).
  Proof.
    intros R T K. pose proof (count _ _ R T) as L. destruct prev as [m|].
    - apply put;[cbn [slot];lia|]. apply args;[exact K|rewrite map_length;lia].
    - apply pack. exact L.
  Qed.
  Lemma before g a prev x m s:
    HostModule.ready g -> signature g a -> permits prev ->
    EchoGuest.prepare g prev a=(x,m) -> EchoReady.invocation g a s m -> intact m.
  Proof.
    intros R T K E V. pose proof (prepare _ _ _ R T K) as D. rewrite E in D.
    split;[exact D|]. destruct (EchoReady.header _ _ _ _ V) as [c [n [k H]]].
    exists n,k. exact (Launch.limit _ _ _ _ _ H).
  Qed.
  Definition valid (x:EchoRam.model):=intact (snd x).
  Local Opaque Snapshot.fetch Snapshot.change HostModule.handle.
  Theorem discipline g:HostModule.ready g -> disciplined (EchoGuest.model g) valid.
  Proof.
    intro R. constructor.
    - constructor.
      + intros [x m] q u v B. cbn [EchoGuest.model Mailbox.external Snapshot.closed Peripheral.read fst snd].
        destruct (Snapshot.fetch _ _ _);[|discriminate]. intro E. injection E as <- _. exact B.
      + intros [x m] q v u [L B]. cbn [EchoGuest.model Mailbox.external Snapshot.closed Peripheral.write fst snd] in *.
        destruct (Snapshot.change _ _ _ _) as [out|] eqn:Y.
        * intro E. injection E as <-.
          exact (conj (commits _ _ _ _ _ L Y) (BoundedPort.change _ _ _ _ _ B Y)).
        * unfold Mailbox.service. destruct (_ && _);[|discriminate].
          destruct (handle _ _ _ _ _ _) as [[[y t] w]|] eqn:G;[|discriminate].
          intro E. injection E as <-. destruct (EchoReply.selection _ _ _ _ _ _ _ _ _ _ G) as [_ [<- _]].
          split;cbn [Mailbox.wrap snd Mailbox.reply].
          -- apply put;[exact I|exact L].
          -- eapply BoundedPort.same;[exact B|]. apply Snapshot.distinct. lia.
    - intros [x m] q u v V H. cbn [EchoGuest.model Mailbox.external Snapshot.closed Peripheral.read fst snd].
      destruct (Snapshot.fetch _ _ _) as [w|] eqn:E;[|discriminate].
      intros _. pose proof (Deploy.code _ _ _ _ _ _ (fits _ R)) as K.
      exact (accepted_read _ _ _ _ (N.lt_le_incl _ _ K) V H E).
    - intros [x m] q v u V H. cbn [EchoGuest.model Mailbox.external Snapshot.closed Peripheral.write fst snd].
      destruct (Snapshot.change _ _ _ _) as [out|] eqn:Y.
      + intros _. exact (proj1 (accepted_write _ _ _ _ _ V H Y)).
      + unfold Mailbox.service. destruct (_ && _) eqn:K;[|discriminate].
        rewrite andb_true_iff,N.eqb_eq,Nat.eqb_eq in K. destruct K as [A F].
        unfold Protection.allowed. now rewrite A,F.
  Qed.
  Local Opaque PowerModel.circuit Sequential.tick PhysicalState.project.
  Theorem complete g m z:HostModule.ready g -> valid m ->
    Invocation.cycle (EchoGuest.model g) m z -> valid (Closed.state z) /\
    exists ps,Closed.conversation (EchoGuest.model g) m Peripheral.Idle
      (Closed.history Sequential.cleared ps) z.
  Proof.
    intros R K [q [rst [ps [Z V]]]]. unfold GateBoot.pins,SiliconExecution.pins in V.
    rewrite (GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge Z) in V.
    pose proof (discipline _ R) as D.
    assert (S:HeadShape.safe (PhysicalState.project Sequential.cleared))
      by (rewrite GateDialogue.cold;exact HeadShape.reset).
    pose proof (trace _ _ D ps Sequential.cleared m Peripheral.Idle z K I S V) as W. split;[|now exists ps].
    exact (BoundedPort.complete _ _ _ _ _ _ (stable _ _ D) K W).
  Qed.
End GuestImage.
