(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Clock.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Mirror Words.
Module Cycle.
  Local Open Scope N_scope.
  Definition view s p r := execute Logic.Bus.pins s p r.
  Definition engine s p r := execute Logic.Engine.cycle s p r.
  Definition arithmetic_step s p r d := run Logic.Numeric.cycle s p r d.
  Theorem split s p r :
    Clock.next s p r =
    if observation r then view s p r else
    if truth (p RstN) then arithmetic_step s p r (engine s p r) else 0.
  Proof.
    rewrite Clock.select. unfold Clock.step,Logic.program.
    destruct (observation r); reflexivity.
  Qed.
  Lemma both_run a b s p r d :
    run (both a b) s p r d = run b s p r (run a s p r d).
  Proof. reflexivity. Qed.
  Lemma if_run c a b s p r d :
    run (either c a b) s p r d =
    if truth (compute c s p) then run a s p r d else run b s p r d.
  Proof. reflexivity. Qed.
  Lemma if_yes c a b s p r d :
    truth (compute c s p) = true ->
    run (either c a b) s p r d = run a s p r d.
  Proof. intro E. now rewrite if_run,E. Qed.
  Lemma if_no c a b s p r d :
    truth (compute c s p) = false ->
    run (either c a b) s p r d = run b s p r d.
  Proof. intro E. now rewrite if_run,E. Qed.
  Definition select {T} {H:FiniteType T} n k (xs:list (T*patch)) (d:patch) :=
    List.fold_right (fun row tail =>
       if k =? clip n (number (fst row)) then snd row else tail) d xs.
  Lemma dispatch_run {T} {H:FiniteType T} n (v:signal n) xs def s p r d :
    run (@Logic.dispatch T H n v xs def) s p r d =
    run (select n (compute v s p) xs def) s p r d.
  Proof.
    induction xs as [|[k a] xs IH]; [reflexivity|].
    cbn [select Logic.dispatch Logic.switch map fold_right fst snd].
    rewrite if_run.
    change (truth (compute (Logic.is v (number k)) s p))
      with (truth (flag (compute v s p =? clip n (number k)))).
    rewrite truth_flag. destruct (_ =? _); [reflexivity|exact IH].
  Qed.
  Definition controller (k:N) :=
    select 7 k Logic.Engine.transitions (Logic.Bus.trap 8).
  Definition operation (k:N) : patch.
  Proof.
    let expr := eval unfold Logic.Numeric.cycle in Logic.Numeric.cycle in
    lazymatch expr with
      | both _ (@Logic.dispatch _ _ _ _ ?rows ?d) => exact (select 5 k rows d)
    end.
  Defined.
  Definition bus k := (k =? 6) || (k =? 7) || (k =? 8).
  Definition clear_done r d := if reg_eq_dec Done r then 0 else d.
  Lemma arithmetic_case s p r d :
    arithmetic_step s p r d = run (operation (s NState)) s p r (clear_done r d).
  Proof.
    unfold arithmetic_step,Logic.Numeric.cycle. rewrite both_run,dispatch_run. reflexivity.
  Qed.
  Lemma idle s p r d :
    s NState = 0 -> s State <> 17 ->
    arithmetic_step s p r d = clear_done r d.
  Proof.
    intros A B. rewrite arithmetic_case,A.
    change (run Logic.Numeric.issue s p r (clear_done r d) = clear_done r d).
    unfold Logic.Numeric.issue, Logic.when_. rewrite if_run.
    change (truth (compute (Logic.in_state Issue) s p)) with (truth (flag (s State =? 17))).
    rewrite truth_flag, (proj2 (N.eqb_neq _ _) B). reflexivity.
  Qed.
  Lemma valid s p :
    truth (compute Logic.Bus.valid s p) = bus (s State).
  Proof.
    change (truth (N.lor (flag (s State =? 6))
       (N.lor (flag (s State =? 7)) (N.lor (flag (s State =? 8)) 0))) = bus (s State)).
    unfold bus. now destruct (s State =? 6),(s State =? 7),(s State =? 8).
  Qed.
  Lemma engine_case s p r :
    engine s p r = run (if bus (s State) then Logic.Bus.advance else controller (s State))
                        s p r (s r).
  Proof.
    unfold engine,execute,Logic.Engine.cycle. rewrite if_run,valid.
    destruct (bus _); [reflexivity|]. rewrite dispatch_run. reflexivity.
  Qed.

  Definition normal s := s NState = 0 /\ s Done = 0.
  Lemma run_idle (s:file) (p:pins) r :
    normal s -> s State <> 17 -> p RstN = 1 -> observation r = false ->
    Clock.next s p r = clear_done r (engine s p r).
  Proof.
    intros [A D] B R I. rewrite split,I,R. exact (idle _ _ _ _ A B).
  Qed.
  Definition pads (data control:N) : Processor.inputs :=
    fun i => Bits.of_N (input_width i)
       (match i with UI => data | UIO => control | _ => 1 end).
  Lemma button a b : sampled (pads a b) RstN = 1.
  Proof. reflexivity. Qed.
  Lemma data_pin a b : a < 256 -> sampled (pads a b) UI = a.
  Proof. intro A. unfold sampled,pads. apply Bits.to_N_of_N_lt. exact A. Qed.
  Lemma control_pin a b : b < 256 -> sampled (pads a b) UIO = b.
  Proof. intro B. unfold sampled,pads. apply Bits.to_N_of_N_lt. exact B. Qed.
  Definition pulse s a b := Clock.next s (sampled (pads a b)).
  Definition reaches s (ps:list Processor.inputs) :=
    fold_left (fun t p => Clock.next t (sampled p)) ps s.
  Lemma appended s ps qs : reaches s (ps++qs) = reaches (reaches s ps) qs.
  Proof. apply fold_left_app. Qed.
  Theorem actual s ps :
    reaches (saved s) ps = saved (fold_left Processor.rule_step ps s).
  Proof.
    unfold reaches. revert s. induction ps as [|p ps IH]; intros s; [reflexivity|].
    cbn [fold_left]. rewrite <-Clock.advance. apply IH.
  Qed.
  Definition well s := forall r, s r < modulus (width r).
  Theorem range s : well (saved s).
  Proof. intro r. rewrite get_saved. apply Bits.to_N_bounded. Qed.
End Cycle.
