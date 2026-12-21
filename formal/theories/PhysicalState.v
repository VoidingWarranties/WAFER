(* SPDX-License-Identifier: Apache-2.0 *)
(* Shadow output fields exist only to sample combinational pins. The next
   clock observes no such field, even for a malformed incoming command. *)
From WAFER Require Export Cycle Symbolic.
From Coq Require Import List Bool NArith Lia.
Import ListNotations Processor Mirror Words Combinational.
Module PhysicalState.
  Local Open Scope N_scope.
  Definition clear (s:file) := cache (fun i => if observation i then 0 else s i).
  Lemma read_clear s i : clear s i = if observation i then 0 else s i.
  Proof. apply get. Qed.
  Lemma same s t :
    (forall r, observation r = false -> s r = t r) -> clear s = clear t.
  Proof.
    intro H. apply cache_eq. intro r.
    destruct (observation r) eqn:E; [reflexivity|now apply H].
  Qed.
  Lemma fixed s : clear (clear s) = clear s.
  Proof. apply same. intros r E. now rewrite read_clear,E. Qed.
  Definition blank (s:bank) : bank :=
    ContextEnv.(create) (V:=R)
      (fun r => if observation r then Bits.of_N (width r) 0 else ContextEnv.(getenv) s r).
  Lemma blank_eq s r :
    observation r = false -> ContextEnv.(getenv) (blank s) r = ContextEnv.(getenv) s r.
  Proof. intro O. unfold blank. now rewrite getenv_create,O. Qed.
  Lemma invisible s p g t (a:act g t) : Symbolic.supported a = true ->
    eval (blank s) p a = eval s p a.
  Proof.
    induction a; cbn [Symbolic.supported eval]; intro H; try discriminate; try reflexivity.
    - rewrite !andb_true_iff in H. rewrite IHa1,IHa2,IHa3; tauto.
    - apply blank_eq. now apply negb_true_iff.
    - apply andb_true_iff in H. rewrite IHa; tauto.
    - rewrite !andb_true_iff in H. rewrite IHa1,IHa2; tauto.
  Qed.
  Definition project s := clear (saved s).
  Lemma convert s : project s = saved (blank s).
  Proof.
    apply cache_eq. intro r. unfold blank. rewrite getenv_create.
    destruct (observation r); [now rewrite Bits.to_N_of_N_mod,N.Div0.mod_0_l|apply get_saved].
  Qed.
  Local Opaque rule_step Combinational.result.
  Theorem sample s p :
    Clock.next (project s) (sampled p) = saved (rule_step s p).
  Proof.
    rewrite convert,<-Clock.advance. apply cache_eq. intro r.
    rewrite !scheduled. now rewrite invisible by apply Symbolic.coverage.
  Qed.
  Definition tick s p := clear (Clock.next s (sampled p)).
  Lemma next s p : tick (project s) p = project (rule_step s p).
  Proof. unfold tick. now rewrite sample. Qed.
  Definition outputs (s:file) := (s Out,s IO,s OE).
  Definition no_inputs : pins := fun _ => 0.
  Definition observe (s:file) := outputs (Cycle.view s no_inputs).
  Lemma pins s p : outputs (Clock.next s p) = observe s.
  Proof.
    unfold outputs. rewrite !Cycle.split. reflexivity.
  Qed.
  Theorem sampled_outputs s p :
    outputs (saved (rule_step s p)) = observe (project s).
  Proof. rewrite <-sample. apply pins. Qed.
  Definition active s := Cycle.normal s /\ Cycle.bus (s State) = true.
  Lemma not_issue s : active s -> s State <> 17.
  Proof. intros [_ A] E. rewrite E in A. discriminate. Qed.
  Lemma communicating s p r :
    active s -> sampled p RstN = 1 -> observation r = false ->
    Clock.next s (sampled p) r =
      Cycle.clear_done r (run Logic.Bus.advance s (sampled p) r (s r)).
  Proof.
    intros A B C. rewrite (Cycle.run_idle _ _ _ (proj1 A) (not_issue _ A) B C).
    now rewrite Cycle.engine_case,(proj2 A).
  Qed.
  Definition bit i x := truth (field i 1 x).
  Theorem stall s p :
    active s -> sampled p RstN = 1 -> bit 0 (sampled p UIO) = false ->
    tick s p = clear s.
  Proof.
    intros A R B. apply same. intros r O. rewrite (communicating _ _ _ A R O).
    unfold Logic.Bus.advance,Logic.when_. rewrite Cycle.if_run.
    change (truth (compute Logic.Bus.ready s (sampled p))) with (bit 0 (sampled p UIO)).
    rewrite B. change (Cycle.clear_done r (s r) = s r).
    unfold Cycle.clear_done. destruct (reg_eq_dec Done r) as [<-|]; [symmetry;exact (proj2 (proj1 A))|reflexivity].
  Qed.
  Definition empty := clear (fun _=>0).
  Theorem reset s p : sampled p RstN = 0 -> tick s p = empty.
  Proof.
    intro R. apply same. intros r O. rewrite Cycle.split,O,R. reflexivity.
  Qed.
  Theorem fault s p :
    active s -> sampled p RstN = 1 -> bit 0 (sampled p UIO) = true ->
    bit 1 (sampled p UIO) = true ->
    tick s p State = number Halt /\ tick s p Status = 10.
  Proof.
    intros A R B C. unfold tick. rewrite !read_clear.
    rewrite (communicating s p State A R eq_refl),(communicating s p Status A R eq_refl).
    unfold Logic.Bus.advance,Logic.when_. rewrite !Cycle.if_run.
    change (truth (compute Logic.Bus.ready s (sampled p))) with (bit 0 (sampled p UIO)).
    change (truth (compute Logic.Bus.failed s (sampled p))) with (bit 1 (sampled p UIO)).
    rewrite B,C. split; reflexivity.
  Qed.
  Theorem wait_hardware s p :
    active (project s) -> sampled p RstN = 1 -> bit 0 (sampled p UIO) = false ->
    project (rule_step s p) = project s /\
    forall q, outputs (saved (rule_step (rule_step s p) q)) =
              outputs (saved (rule_step s p)).
  Proof.
    intros A R B. assert (I:project (rule_step s p) = project s).
    { rewrite <-next,(stall _ _ A R B). apply fixed. }
    split; [exact I|]. intro q. now rewrite !sampled_outputs,I.
  Qed.
  Theorem valid s : Cycle.well (project s).
  Proof.
    intro i. unfold project. rewrite read_clear. destruct (observation i).
    - pose proof (nz (width i)). lia.
    - apply Cycle.range.
  Qed.
  Theorem recovered s p : sampled p RstN = 0 -> project (rule_step s p) = empty.
  Proof. intro R. rewrite <-next. now apply reset. Qed.
End PhysicalState.
