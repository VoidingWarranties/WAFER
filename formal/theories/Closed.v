(* SPDX-License-Identifier: Apache-2.0 *)
(* A finite execution certificate is an actual pin-level interaction.
   A nonempty reply includes a final sampling edge for HALT. *)
From WAFER Require Export Peripheral.
From Coq Require Import List Bool NArith Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module Closed.
  Local Open Scope N_scope.
  Record result (M:Type) := Result {
    state:M; status:N; log:list event; clocks:nat
  }.
  Arguments Result {_} _ _ _ _.
  Arguments state {_} _.
  Arguments status {_} _.
  Arguments log {_} _.
  Arguments clocks {_} _.
  Definition finish {M} (m:M) n := Result m n [] 1.
  Definition prefix {M} events (z:result M) :=
    Result (state z) (status z) (events++log z) (S (clocks z)).
  Definition valid (s:file) :=
    (s NState =? 0) && (s Done =? 0) && Cycle.bus (s State).
  Lemma active_ok s : valid s = true -> active s.
  Proof.
    unfold valid,active,Cycle.normal. now rewrite !andb_true_iff,!N.eqb_eq.
  Qed.
  Definition idle := Cycle.pads 0 0.
  Definition history s ps :=
    List.combine ps (map (fun b => outputs (saved b)) (Processor.trace rule_step s ps)).
  Local Opaque rule_step tick project observe respond.
  Lemma head b p ps :
    history b (p::ps) = (p, observe (project b)) :: history (rule_step b p) ps.
  Proof. unfold history. cbn [trace map combine]. now rewrite sampled_outputs. Qed.
  Section Run.
    Context {M:Type} (io:port M).
    Inductive conversation : M -> link -> list (inputs*lanes) -> result M -> Prop :=
    | Finished m l w n : respond io m l w = Some (Stop n) ->
        conversation m l [(idle,w)] (finish m n)
    | Accepted m l w a c t m' es hs z :
        respond io m l w = Some (Drive a c t m' es) -> conversation m' t hs z ->
        conversation m l ((Cycle.pads a c,w)::hs) (prefix es z)
    | Held m l w p hs z :
        enabled w = true -> sampled p RstN = 1 -> bit 0 (sampled p UIO) = false ->
        conversation m l hs z -> conversation m l ((p,w)::hs) z.
    Fixpoint run (fuel:nat) m l s : option (result M) :=
      match fuel with
      | O => None
      | S n =>
        let w := observe s in
        if enabled w && negb (valid s) then None else
        match respond io m l w with
        | Some (Stop code) => Some (finish m code)
        | Some (Drive a c t m' es) =>
            option_map (prefix es) (run n m' t (tick s (Cycle.pads a c)))
        | None => None
        end
      end.
    Lemma held b m l ps z p :
      active (project b) -> enabled (observe (project b)) = true ->
      sampled p RstN = 1 -> bit 0 (sampled p UIO) = false ->
      conversation m l (history (rule_step b p) ps) z ->
      conversation m l (history b (p::ps)) z.
    Proof.
      intros A V R B H. rewrite head. now apply Held.
    Qed.
    Definition wait (delays:nat->nat) n w :=
      if enabled w then repeat idle (delays n) else [].
    Fixpoint drive (fuel:nat) (delays:nat->nat) m l s :=
      match fuel with
      | O => []
      | S n =>
        let w := observe s in
        wait delays n w ++
        match respond io m l w with
        | Some (Stop _) => [idle]
        | Some (Drive a c t m' _) =>
            Cycle.pads a c::drive n delays m' t (tick s (Cycle.pads a c))
        | None => []
        end
      end.
    Lemma pause m l s ps z delays n :
      enabled (observe s) && negb (valid s) = false ->
      (forall b, project b = s -> conversation m l (history b ps) z) ->
      forall b, project b = s ->
        conversation m l (history b (wait delays n (observe s) ++ ps)) z.
    Proof.
      unfold wait. destruct (enabled (observe s)) eqn:V; [|now cbn;auto].
      cbn [andb]. rewrite negb_false_iff. intro A. apply active_ok in A.
      intro H. induction (delays n) as [|k IH]; intros b B; [now apply H|].
      cbn [repeat app]. pose proof A as C. rewrite <-B in C.
      apply held; [exact C|now rewrite B|reflexivity|reflexivity|].
      apply IH. now rewrite (proj1 (wait_hardware b idle C eq_refl eq_refl)).
    Qed.
    Theorem realizable fuel m l s z :
      run fuel m l s = Some z ->
      forall delays b, project b = s ->
        conversation m l (history b (drive fuel delays m l s)) z.
    Proof.
      revert m l s z. induction fuel as [|n IH]; intros m l s z E ds; [discriminate|].
      cbn [run] in E. cbn [drive].
      destruct (_ && _) eqn:V; [discriminate|].
      apply (pause _ _ _ _ _ _ _ V).
      destruct (respond _ _ _ _) as [[status|a c t m' es]|] eqn:R; [| |discriminate].
      - injection E as <-. intros b B. rewrite head,B.
        exact (Finished m l _ _ R).
      - destruct (run n _ _ _) as [w|] eqn:K; [|discriminate].
        injection E as <-. intros b B. rewrite head,B.
        eapply Accepted; [exact R|]. apply (IH _ _ _ _ K).
        now rewrite <-next,B.
    Qed.
    Theorem unique ps b m l w :
      conversation m l (history b ps) w ->
      forall fuel z, run fuel m l (project b) = Some z -> w = z.
    Proof.
      revert b m l w. induction ps as [|p ps IH]; intros b m l w C [|n] z E;
        try discriminate.
      { change (conversation m l [] w) in C. inversion C. }
      rewrite head in C. cbn [run] in E.
      destruct (_ && _) eqn:V; [discriminate|].
      inversion C as [m0 l0 w0 code R|m0 l0 w0 a c t m' es hs u R D|
                      m0 l0 w0 p0 hs z0 V' R F D]; subst.
      - rewrite R in E. now injection E.
      - rewrite R in E. rewrite next in E.
        destruct (run _ _ _ _) as [res|] eqn:G; [|discriminate].
        injection E as <-. f_equal. eapply IH; eauto.
      - rewrite V' in V. cbn [andb] in V. apply negb_false_iff,active_ok in V.
        pose proof (proj1 (wait_hardware b p V R F)) as K.
        apply (IH _ _ _ _ D (S n) z). rewrite K.
        cbn [run]. rewrite V'. cbn [andb]. unfold active,Cycle.normal in V.
        destruct V as [[N O] B]. unfold valid. now rewrite N,O,B.
    Qed.
  End Run.
  Lemma size_min {M} (io:port M) m l hs z :
    conversation io m l hs z -> (clocks z <= List.length hs)%nat.
  Proof.
    intro H. induction H; cbn [clocks finish prefix length]; lia.
  Qed.
  Theorem exact_run {M} (io:port M) fuel m l s z b :
    run io fuel m l s = Some z -> project b = s ->
    (forall ps w, conversation io m l (history b ps) w -> w = z) /\
    forall delays, conversation io m l (history b (drive io fuel delays m l s)) z.
  Proof.
    intros H P. subst s. split.
    - intros ps w C. exact (unique _ _ _ _ _ _ C _ _ H).
    - intros ds. exact (realizable _ _ _ _ _ _ H ds b eq_refl).
  Qed.
  Definition gate_view (s:packed_bank) :=
    (Bits.to_N (ContextEnv.(getenv) s Out),
     Bits.to_N (ContextEnv.(getenv) s IO),
     Bits.to_N (ContextEnv.(getenv) s OE)).
  Lemma gate_view_correct s : gate_view (lower_r s) = outputs (saved s).
  Proof.
    unfold gate_view,outputs,Lowering.lower_r. rewrite !getenv_map,!get_saved. reflexivity.
  Qed.
  Definition gate_history s ps :=
    List.combine ps (map gate_view (Processor.trace Processor.gate_step (lower_r s) ps)).
  Theorem gates s ps : gate_history s ps = history s ps.
  Proof.
    unfold gate_history,history. rewrite trace_compilation,map_map. f_equal.
  Qed.
End Closed.
