(* SPDX-License-Identifier: Apache-2.0 *)
(* Relate the actual Kôika schedule to pure per-field expressions. Reading
   port 0 can extend the scheduler log but cannot change its write footprint. *)
From Sable Require Import Processor.
From Coq Require Import Bool List.
Import ListNotations TypedSyntax Processor.

Module Combinational.
  Definition act := TypedSyntax.action unit string string R Sigma.
  Definition logs := Log R ContextEnv.
  Definition result r := value (if observation r then Bus.pins else update) r.

  Fixpoint pure {g t} (a:act g t) : bool :=
    match a with
    | Const _ => true
    | Read P0 r => negb (observation r)
    | If b x y => pure b && pure x && pure y
    | Binop _ x y => pure x && pure y
    | Unop _ x | ExternalCall _ x => pure x
    | _ => false
    end.

  Definition default (t:type) : type_denote t := value_of_bits (Bits.zeroes (type_sz t)).
  Fixpoint eval (s:bank) (p:inputs) {g t} (a:act g t) : type_denote t :=
    match a in TypedSyntax.action _ _ _ _ _ _ tau return type_denote tau with
    | Const v => v
    | Read _ r => ContextEnv.(getenv) s r
    | If b x y => if Bits.single (eval s p b) then eval s p x else eval s p y
    | Unop op x => PrimSpecs.sigma1 op (eval s p x)
    | Binop op x y => PrimSpecs.sigma2 op (eval s p x) (eval s p y)
    | ExternalCall i x => sigma p i (eval s p x)
    | Fail tau => default tau
    | @Var _ _ _ _ _ _ _ _ _ tau _ => default tau
    | Assign _ _ => Bits.nil
    | @Seq _ _ _ _ _ _ _ _ tau _ _ => default tau
    | @Bind _ _ _ _ _ _ _ _ _ tau _ _ _ => default tau
    | Write _ _ _ => Bits.nil
    | @InternalCall _ _ _ _ _ _ _ _ tau _ _ _ _ => default tau
    | @APos _ _ _ _ _ _ _ _ tau _ _ => default tau
    end.

  Definition keep {T:Type} (entry:@LogEntry T) :=
    match entry with LE LogRead P0 _ => false | _ => true end.
  Definition projection (l:logs) r :=
    filter keep (ContextEnv.(getenv) l r).
  Definition compatible (l:logs) :=
    forall r, observation r = false -> projection l r = [].
  Definition same (l l':logs) := forall r, projection l' r = projection l r.
  Lemma same_trans l l' l'' : same l l' -> same l' l'' -> same l l''.
  Proof. intros X Y r. now rewrite Y,X. Qed.
  Lemma read_only l r : same l (log_cons r (LE LogRead P0 tt) l).
  Proof.
    intro i. unfold projection, log_cons.
    destruct (reg_eq_dec r i) as [->|N].
    - rewrite get_put_eq. reflexivity.
    - rewrite get_put_neq; auto.
  Qed.
  Lemma projection_app (l r:logs) i :
    projection (log_app l r) i = projection l i ++ projection r i.
  Proof. unfold projection, log_app. rewrite getenv_map2. apply filter_app. Qed.
  Lemma projection_empty i : projection log_empty i = [].
  Proof. unfold projection, log_empty. rewrite getenv_create. reflexivity. Qed.
  Lemma clean l r : projection l r = [] ->
    log_existsb l r is_write0 = false /\ log_existsb l r is_write1 = false /\
    log_existsb l r is_read1 = false.
  Proof.
    unfold projection, log_existsb.
    induction (ContextEnv.(getenv) l r) as [|[[] [] v] tail IH]; cbn;
      intros E; try discriminate; auto.
  Qed.
  Lemma available l i : compatible l -> observation i = false ->
    may_read l P0 i = true.
  Proof.
    intros C E. destruct (clean _ _ (C i E)) as [A [B _]].
    unfold may_read. now rewrite A,B.
  Qed.
  Lemma writable l a i :
    projection l i = [] -> projection a i = [] -> may_write l a P0 i = true.
  Proof.
    intros A B. assert (H : projection (log_app a l) i = []) by (rewrite projection_app,A,B; reflexivity).
    destruct (clean _ _ H) as [X [Y Z]]. unfold may_write. now rewrite X,Y,Z.
  Qed.
  Lemma eval_ok (s:bank) (p:inputs) (sched:logs) :
    compatible sched ->
    forall g t (a:act g t) (ctx:TypedSemantics.tcontext g) (l:logs),
    pure a = true -> exists l',
      interp_action s (sigma p) ctx sched l a = Some (l',eval s p a,ctx) /\ same l l'.
  Proof.
    intro C. intros g t a. induction a; intros ctx l H; cbn [pure] in H; try discriminate.
    - exists l. split; [reflexivity|intro r; reflexivity].
    - rewrite !Bool.andb_true_iff in H. destruct H as [[P X] Y].
      destruct (IHa1 ctx l P) as [l1 [E1 S1]].
      cbn [interp_action eval]. rewrite E1. cbn.
      destruct (Bits.single (eval s p a1)).
      + destruct (IHa2 ctx l1 X) as [l2 [E2 S2]].
        exists l2. split; [exact E2|eapply same_trans; eauto].
      + destruct (IHa3 ctx l1 Y) as [l2 [E2 S2]].
        exists l2. split; [exact E2|eapply same_trans; eauto].
    - destruct port; [|discriminate]. apply negb_true_iff in H.
      cbn [interp_action eval]. rewrite (available _ _ C H).
      eexists. split; [reflexivity|apply read_only].
    - destruct (IHa ctx l H) as [l1 [E S]].
      cbn [interp_action eval]. rewrite E. exists l1. auto.
    - apply Bool.andb_true_iff in H. destruct H as [X Y].
      destruct (IHa1 ctx l X) as [l1 [E1 S1]].
      destruct (IHa2 ctx l1 Y) as [l2 [E2 S2]].
      cbn [interp_action eval]. rewrite E1. cbn. rewrite E2.
      exists l2. split; [reflexivity|eapply same_trans; eauto].
    - destruct (IHa ctx l H) as [l1 [E S]].
      cbn [interp_action eval]. rewrite E. exists l1. auto.
  Qed.
  Lemma written (r:reg) (v:type_denote (R r)) (l:logs) :
    projection (log_cons r (LE LogWrite P0 v) l) r =
      LE LogWrite P0 v :: projection l r.
  Proof. unfold projection, log_cons. rewrite get_put_eq. reflexivity. Qed.
  Lemma skipped (r i:reg) (v:type_denote (R r)) (l:logs) :
    r <> i -> projection (log_cons r (LE LogWrite P0 v) l) i = projection l i.
  Proof. intro N. unfold projection, log_cons. rewrite get_put_neq; auto. Qed.

  Lemma emit_ok s p sched (P:patch) rs :
    compatible sched -> NoDup rs ->
    (forall r, In r rs -> pure (value P r) = true) ->
    (forall r, In r rs -> projection sched r = []) ->
    forall a, (forall r, In r rs -> projection a r = []) ->
    exists a', interp_action s (sigma p) CtxEmpty sched a (emit P rs) =
                  Some (a',Bits.nil,CtxEmpty) /\
       forall r, projection a' r =
           if in_dec reg_eq_dec r rs then [LE LogWrite P0 (eval s p (value P r))]
           else projection a r.
  Proof.
    intros C D. induction D as [|x xs N D IH]; intros V B a A.
    - exists a. split; [reflexivity|intro; reflexivity].
    - destruct (eval_ok s p sched C _ _ _ CtxEmpty a (V x (or_introl eq_refl)))
        as [b [Hb S]].
      assert (W : may_write sched b P0 x = true).
      { apply writable; [apply B|rewrite S; apply A]; now left. }
      set (c := log_cons x (LE LogWrite P0 (eval s p (value P x))) b).
      assert (K : forall r, In r xs -> projection c r = []).
      { intros r H. unfold c. rewrite skipped; [rewrite S; apply A; now right|].
        intro E. subst. contradiction. }
      destruct (IH (fun r R => V r (or_intror R)) (fun r R => B r (or_intror R)) c K)
        as [d [Hd L]].
      exists d. split.
      + change (interp_action s (sigma p) CtxEmpty sched a
           (Seq (Write P0 x (value P x)) (emit P xs)) = Some (d,Bits.nil,CtxEmpty)).
        cbn [interp_action]. setoid_rewrite Hb. cbn [opt_bind]. setoid_rewrite W. exact Hd.
      + intro i. rewrite L. destruct (in_dec reg_eq_dec i xs) as [Y|Z].
        * destruct (in_dec reg_eq_dec i (x::xs)); [reflexivity|]. exfalso; auto with datatypes.
        * unfold c. destruct (reg_eq_dec x i) as [E|E].
          -- subst i. rewrite written,S,A by now left.
             destruct (in_dec reg_eq_dec x (x::xs)); [reflexivity|]. exfalso; auto with datatypes.
          -- rewrite skipped,S by exact E.
             destruct (in_dec reg_eq_dec i (x::xs)) as [[Eq|Y]|]; congruence.
  Qed.
  Lemma committed (s:bank) l i (v:type_denote (R i)) :
    projection l i = [LE LogWrite P0 v] ->
    ContextEnv.(getenv) (commit_update s l) i = v.
  Proof.
    unfold projection, commit_update. rewrite getenv_create.
    unfold latest_write, log_find.
    induction (ContextEnv.(getenv) l i) as [|[[] [] x] tl IH]; cbn; intro H;
      try discriminate; try apply IH; try assumption.
    apply (f_equal (list_find_opt log_latest_write_fn)) in H. cbn in H. now injection H.
  Qed.
  Definition outputs := [Out;IO;OE].
  Lemma no_dups : NoDup outputs /\ NoDup fields.
  Proof.
    assert (A : outputs = nodup reg_eq_dec outputs) by (vm_compute; reflexivity).
    assert (B : fields = nodup reg_eq_dec fields) by (vm_compute; reflexivity).
    split; [rewrite A|rewrite B]; apply NoDup_nodup.
  Qed.
  Lemma split_regs r :
    (if in_dec reg_eq_dec r outputs then true else false) = observation r /\
    (if in_dec reg_eq_dec r fields then true else false) = negb (observation r).
  Proof. destruct r; vm_compute; split; reflexivity. Qed.

  Lemma observes r : In r outputs -> observation r = true.
  Proof.
    intros H. rewrite <- (proj1 (split_regs r)). destruct (in_dec reg_eq_dec r outputs); [reflexivity|contradiction].
  Qed.
  Lemma physical r : In r fields -> observation r = false.
  Proof.
    intros H. pose proof (proj2 (split_regs r)) as K.
    destruct (in_dec reg_eq_dec r fields); [|contradiction].
    destruct (observation r); cbn in K; congruence.
  Qed.
  Theorem all_pure : forall r, pure (result r) = true.
  Proof. destruct r; vm_compute; reflexivity. Qed.
  Lemma apply_rule s p sched P rs :
    compatible sched -> NoDup rs ->
    (forall r, In r rs -> pure (value P r) = true) ->
    (forall r, In r rs -> projection sched r = []) ->
    exists l, interp_rule s (sigma p) sched (emit P rs) = Some l /\
      forall r, projection (log_app l sched) r =
        if in_dec reg_eq_dec r rs then [LE LogWrite P0 (eval s p (value P r))]
        else projection sched r.
  Proof.
    intros C D V B.
    destruct (emit_ok s p sched P rs C D V B log_empty (fun r _ => projection_empty r))
      as [a [H Ka]].
    exists a. split.
    - unfold interp_rule. setoid_rewrite H. reflexivity.
    - intro r. rewrite projection_app,Ka,projection_empty.
      destruct (in_dec reg_eq_dec r rs); [rewrite B by assumption|]; reflexivity.
  Qed.
  Lemma clean_start : compatible log_empty.
  Proof. intros i _. apply projection_empty. Qed.
  Lemma observed s p :
    exists l, interp_rule s (sigma p) log_empty (rules Observe) = Some l /\
      compatible (log_app l log_empty) /\
      forall i, projection (log_app l log_empty) i =
        if observation i then [LE LogWrite P0 (eval s p (result i))] else [].
  Proof.
    assert (V : forall r, In r outputs -> pure (value Bus.pins r) = true).
    { intros r H. pose proof (all_pure r) as K.
      unfold result in K. rewrite (observes r H) in K. exact K. }
    destruct (apply_rule s p _ Bus.pins outputs clean_start (proj1 no_dups) V
                   (fun r _ => projection_empty r)) as [l [L M]].
    exists l. split; [exact L|].
    assert (E : forall i, projection (log_app l log_empty) i =
        if observation i then [LE LogWrite P0 (eval s p (result i))] else []).
    { intro i. rewrite M, projection_empty. unfold result.
      pose proof (proj1 (split_regs i)) as K.
      destruct (in_dec reg_eq_dec i outputs); rewrite <- K; reflexivity. }
    split; [intros i N; rewrite E,N; reflexivity|exact E].
  Qed.

  Local Opaque interp_rule emit value eval update fields Bus.pins.
  Theorem scheduled s p i :
    ContextEnv.(getenv) (rule_step s p) i = eval s p (result i).
  Proof.
    destruct (observed s p) as [obs [O [C M]]].
    assert (V : forall r, In r fields -> pure (value update r) = true).
    { intros r H. pose proof (all_pure r) as K.
      unfold result in K. rewrite (physical r H) in K. exact K. }
    destruct (apply_rule s p _ update fields C (proj2 no_dups) V
       (fun r H => C r (physical r H))) as [l [L X]].
    change (interp_rule s (sigma p) (log_app obs log_empty) (rules Tick) = Some l) in L.
    unfold rule_step, interp_cycle, interp_scheduler.
    cbn [sched interp_scheduler']. rewrite O. cbn beta iota.
    rewrite L. cbn beta iota.
    apply committed. rewrite X,M. unfold result.
    pose proof (proj2 (split_regs i)) as K.
    destruct (in_dec reg_eq_dec i fields); destruct (observation i); try discriminate; reflexivity.
  Qed.
  Theorem compiled s p i :
    ContextEnv.(getenv) (gate_step (lower_r s) p) i =
      bits_of_value (tau:=R i) (eval s p (result i)).
  Proof.
    rewrite edge. unfold Lowering.lower_r.
    rewrite getenv_map. rewrite scheduled. reflexivity.
  Qed.
End Combinational.
