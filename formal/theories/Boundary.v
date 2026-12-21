(* SPDX-License-Identifier: Apache-2.0 *)
(* The cut through the state and combinational pins. The state indices
   and the pin indices are disjoint. The observations use no feedback. *)
From WAFER Require Export Powered.
From Coq Require Import List Bool Lia ZArith.
Import ListNotations Processor Combinational Aig.

Module Boundary.
  Local Open Scope uint63_scope.
  Definition zero : Valuation.t := fun _ => false.
  Definition frame (q e:Valuation.t) : Valuation.t :=
    fun i => if i =? 0 then true else if i =? 1 then false else
              if i <=? 624 then q i else e i.
  Lemma frame_wf q e : Valuation.wf (frame q e).
  Proof. split; [reflexivity|discriminate]. Qed.
  Definition bits_of (s:bank) r := vect_to_list (ContextEnv.(getenv) s r).
  Definition saved s := flat_map (bits_of s) fields.
  Definition visible s := flat_map (bits_of s) outputs.
  Definition view q := map (value (frame q zero)) Powered.codes.
  Definition related q s := saved s = view q.
  Lemma width_ok s r : List.length (bits_of s r) = width r.
  Proof. apply vect_to_list_length. Qed.
  Lemma split_same {X:Type} (a b c d:list X) :
    List.length a = List.length c -> a ++ b = c ++ d -> a = c /\ b = d.
  Proof.
    revert c. induction a as [|x a IH]; intros [|y c] L H; cbn in *;
      try discriminate; [auto|].
    injection H as -> E. destruct (IH c ltac:(lia) E) as [-> ->]. auto.
  Qed.
  Lemma lookup s t rs :
    flat_map (bits_of s) rs = flat_map (bits_of t) rs ->
    forall r, In r rs -> ContextEnv.(getenv) s r = ContextEnv.(getenv) t r.
  Proof.
    induction rs as [|i rs IH]; [intros _ r H; contradiction|].
    intro H. cbn [flat_map] in H.
    destruct (split_same (bits_of s i) _ (bits_of t i) _ ltac:(now rewrite !width_ok) H) as [V E].
    intros r [<- | I]; [apply vect_to_list_inj; exact V|now apply IH].
  Qed.
  Local Opaque rule_step gate_step result fields registers Powered.codes.
  Lemma saved_ok s t : saved s = saved t ->
    forall r, observation r = false -> ContextEnv.(getenv) s r = ContextEnv.(getenv) t r.
  Proof.
    intros H r R. unfold saved in H. refine (lookup s t fields H r _).
    pose proof (proj2 (split_regs r)) as K. rewrite R in K.
    destruct (in_dec reg_eq_dec r fields); [assumption|discriminate].
  Qed.
  Lemma no_feedback s t (p p':Processor.inputs) :
    saved s = saved t -> (forall i, p i = p' i) ->
    forall g tau (a:act g tau), pure a = true -> eval s p a = eval t p' a.
  Proof.
    intros S P g tau a. pose proof (saved_ok _ _ S) as T. clear S. induction a; intro H; cbn [pure] in H; try discriminate H.
    all: cbn [eval].
    - reflexivity.
    - rewrite !andb_true_iff in H. destruct H as [[B U] V].
      now rewrite (IHa1 B), (IHa2 U), (IHa3 V).
    - destruct port; [|discriminate]. apply negb_true_iff in H. exact (T _ H).
    - now rewrite (IHa H).
    - apply andb_true_iff in H as [U V]. now rewrite (IHa1 U), (IHa2 V).
    - exact (P _).
  Qed.
  Lemma independence s t (p p':Processor.inputs) :
    saved s = saved t -> (forall i, p i = p' i) -> rule_step s p = rule_step t p'.
  Proof.
    intros S P. apply equiv_eq. intro r. rewrite !scheduled.
    exact (no_feedback _ _ _ _ S P _ _ _ (all_pure r)).
  Qed.

  Local Transparent fields registers Powered.codes.
  Lemma partition : registers = fields ++ outputs.
  Proof. vm_compute; reflexivity. Qed.
  Lemma state_length s : List.length (saved s) = 623%nat.
  Proof.
    assert (E : forall rs, List.length (flat_map (bits_of s) rs) =
                     fold_right (fun r n => (width r+n)%nat) O rs).
    { induction rs; [reflexivity|]. cbn [fold_right flat_map]. now rewrite app_length,width_ok,IHrs. }
    unfold saved. rewrite E. vm_compute; reflexivity.
  Qed.
  Lemma pins_partition i q e : Cut.pins (frame q e) i = Cut.pins (frame zero e) i.
  Proof. destruct i; vm_compute; reflexivity. Qed.
  Lemma codes_ok : forallb (fun x => (x =? 1) ||
      ((2 <=? Lit.blit x) && (Lit.blit x <=? 624) && Lit.is_pos x)) Powered.codes = true.
  Proof. vm_compute; reflexivity. Qed.
  Lemma view_eq q e : map (value (frame q e)) Powered.codes = view q.
  Proof.
    unfold view. apply map_ext_in. intros x H.
    pose proof (proj1 (forallb_forall _ _) codes_ok x H) as X.
    rewrite orb_true_iff,Uint63.eqb_spec,!andb_true_iff in X.
    destruct X as [-> | [[L U] P]]; [reflexivity|].
    apply Lit.interp_eq_compat. unfold frame. now rewrite U.
  Qed.
  Lemma pack_map {T:Set} (f:nat -> T) n g i :
    vect_to_list (Pins.pack n (fun j => f (g j)) i) =
      map f (vect_to_list (Pins.pack n g i)).
  Proof.
    revert i. induction n; intros i; [reflexivity|].
    cbn [Pins.pack vect_to_list vect_fold_left vect_hd vect_tl vhd vtl map].
    f_equal. apply IHn.
  Qed.
  Lemma saved_frame q e : related q (Cut.state (frame q e)).
  Proof.
    unfold related. rewrite <- (view_eq q e).
    unfold saved, Powered.codes,Pins.slots. rewrite map_map.
    generalize fields. intro rs.
    induction rs as [|r rs IH]; [reflexivity|].
    cbn [flat_map]. rewrite map_app,IH. f_equal.
    unfold bits_of,Cut.state. rewrite getenv_create.
    exact (pack_map (Cut.read (frame q e)) (width r) (Pins.qwire r) O).
  Qed.
  Local Opaque fields Powered.codes.
  Lemma sample_ok s : Cut.sample (lower_r s) = saved s ++ visible s.
  Proof.
    unfold Cut.sample. rewrite partition, flat_map_app.
    assert (E : forall r, vect_to_list (ContextEnv.(getenv) (lower_r s) r) = bits_of s r).
    { intro r. unfold Lowering.lower_r. rewrite getenv_map. reflexivity. }
    unfold saved, visible. f_equal; apply flat_map_ext; exact E.
  Qed.

  Definition supply (p:Processor.inputs) : Valuation.t :=
    fun i => if i <? 633 then
        nth (Z.to_nat (to_Z (i-625))) (vect_to_list (p UI)) false
      else if i <? 641 then
        nth (Z.to_nat (to_Z (i-633))) (vect_to_list (p UIO)) false
      else if i =? 641 then Bits.single (p RstN) else Bits.single (p Ena).
  Definition present q p := frame q (supply p).
  Lemma pin_values q p i : Cut.pins (present q p) i = p i.
  Proof. destruct i; apply vect_to_list_inj; vm_compute; reflexivity. Qed.
  Lemma bridge q s p : related q s ->
    Cut.edge (present q p) =
      saved (rule_step s p) ++ visible (rule_step s p).
  Proof.
    intro H.
    assert (K : saved (Cut.state (present q p)) = saved s).
    { unfold related in H. rewrite H. apply saved_frame. }
    pose proof (independence _ _ _ _ K (pin_values q p)) as E.
    unfold Cut.edge. rewrite Processor.edge,E. apply sample_ok.
  Qed.

  (* A low reset initializes all 623 bits in one sampled edge regardless
     of the prior control state. Pin observations are still pre-edge. *)
  Local Transparent result.
  Lemma zero_reset s (p:Processor.inputs) r :
    Bits.single (p RstN) = false -> observation r = false ->
    ContextEnv.(getenv) (rule_step s p) r = Bits.of_N (width r) 0.
  Proof.
    intros Rst H. rewrite scheduled.
    unfold result. rewrite H. unfold Processor.update, Hardware.value, either, reset.
    destruct (both Engine.cycle Numeric.cycle r);
      cbn [mux eval pin]; unfold sigma; rewrite Rst; reflexivity.
  Qed.
End Boundary.
