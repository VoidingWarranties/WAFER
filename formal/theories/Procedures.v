(* SPDX-License-Identifier: Apache-2.0 *)
(* Static assumptions on a prepared instance. These refer only to
   descriptors, typed code, object addresses and bytes. No execution
   premise appears in the contract. *)
From WAFER Require Export Links Launch.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Procedures.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module F:=FrameClock.
  Module N0:=NativeCall.
  Definition environment p ps ts r :=
    let C:=declarations p in
    Build_t_context (tc_types_t C) (tc_func_t C) (tc_global C) (tc_table C) (tc_memory C)
      (ps++ts) [sigs r] (Some (sigs r)).
  Record body p idx ps r ts es d a z : Prop := {
    descriptor:F.provided (image p) idx d;
    args:F.args d=H.len ps;
    result:F.result d=B.result r;
    count:F.locals d=H.len ts;
    entry:F.entry d=Reader.pc a;
    inside:Reader.pc a<>0;
    original:Z.sequence p a es z;
    delimiter:Z.end_at z;
    checked:be_typing (environment p ps ts r) es (Tf [] (sigs r))
  }.
  Section Functions.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Inductive mapped (imports:bool) p (st:store) idx addr ps r : Prop :=
    | native ts es d a z :
        nth_error (s_funcs st) addr=Some (FC_func_native (inst p) (Tf ps (sigs r)) ts es) ->
        body p idx ps r ts es d a z -> mapped imports p st idx addr ps r
    | foreign fn d : imports=true ->
        nth_error (s_funcs st) addr=Some (FC_func_host (Tf ps (sigs r)) fn) ->
        F.provided (image p) idx d -> F.args d=H.len ps -> F.result d=B.result r ->
        F.entry d=0 -> F.locals d=0 -> mapped imports p st idx addr ps r.
    Record prepared imports p (st:store) : Prop := {
      linked:@Links.linked hf p st;
      lookup:forall idx addr ps r cl,
        idx<2^32 -> nth_error (inst_funcs (inst p)) (N.to_nat idx)=Some addr ->
        nth_error (s_funcs st) addr=Some cl -> @cl_type hf cl=Tf ps (sigs r) ->
        mapped imports p st idx addr ps r
    }.
    Lemma valid imports p (st st':store) :
      prepared imports p st -> functions st st' -> prepared imports p st'.
    Proof.
      intros [L M] E. constructor;[exact (Links.unchanged _ _ _ L E)|].
      intros idx addr ps r cl U X Y Z0. rewrite (proj1 E) in Y.
      destruct (M _ _ _ _ _ U X Y Z0).
      - eapply native;[rewrite (proj1 E);eassumption|eassumption].
      - eapply foreign;[assumption|rewrite (proj1 E);eassumption|eassumption..].
    Qed.
    Lemma address imports p (st:store) m s n c x vs addr r :
      prepared imports p st -> W.request p m s n c x vs r ->
      @W.resolves hf p st c addr vs r -> mapped imports p st (c Aux) addr (map typeof vs) r.
    Proof.
      intros [_ M] [Q0 _] [J [cl [K V]]]. refine (M _ _ _ _ _ _ J K V).
      exact (bound _ (proj1 (P.normal _ _ _ _ _ _ _ _ _ _ Q0)) Aux).
    Qed.
  End Functions.
  Lemma provided p m idx d :
    immutable p m -> F.provided (image p) idx d -> F.provided m idx d.
  Proof. intros M [V E]. split;[exact V|now rewrite M by (right;lia)]. Qed.
  Definition start p vs ts r es a z :=
    Q.Point (N0.frame vs ts (inst p)) r z [] [] a es.
  Lemma locals ts : map typeof (n_zeros ts)=ts.
  Proof.
    induction ts as [|t ts IH];[reflexivity|].
    change (typeof (bitzero t)::map typeof (n_zeros ts)=t::ts). rewrite IH. destruct t;reflexivity.
  Qed.

  Lemma context p vs ts r :
    Display.context p (N0.frame vs ts (inst p)) r []=environment p (map typeof vs) ts r.
  Proof.
    unfold Display.context,World.environment,environment,N0.frame.
    cbn [f_locs]. now rewrite map_app,locals.
  Qed.
  Lemma current p idx vs r ts es d a z m t :
    body p idx (map typeof vs) r ts es d a z ->
    at_pc (rom p) m t a (t SP) [] -> t BP=t CP ->
    Variables.locals m t (t SP) (N0.frame vs ts (inst p)) ->
    Q.current p m t (start p vs ts r es a z).
  Proof.
    intros [_ _ _ _ _ _ U E T0] A G L. pose proof (proj1 L) as K.
    change (anchor t (N0.frame vs ts (inst p))=t SP) in K.
    pose proof (Prefix.running _ _ _ (position _ _ _ _ _ _ A)) as D.
    split.
    - constructor;cbn [start Q.fn Q.scopes Q.returns Q.stop Q.pc Q.body Q.stack].
      + reflexivity.
      + exact E.
      + split;[exact U|]. unfold typed. rewrite context. exact T0.
      + constructor;[now rewrite K|lia| |exact I|exact I].
        change (t CP=t BP+0). lia.
    - unfold Q.height. cbn [start Q.fn Q.pc Q.scopes Q.stack]. now rewrite H.base_nil,K.
  Qed.
  Lemma scratch_clear m a k : scratch m (ClearLocals.clear m a k).
  Proof.
    intros r j V Q0. rewrite ClearLocals.contents,(proj2 (N.eqb_neq _ _) V). reflexivity.
  Qed.
  Lemma scratch_after m c d n : scratch m (N0.after m c d n).
  Proof.
    apply (scratch_join _ (F.make m c d));[apply scratch_write;now right|apply scratch_clear].
  Qed.
  Lemma argument_count vs : H.len (map typeof vs)=N.of_nat (length vs).
  Proof. unfold H.len. now rewrite map_length. Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma invoke (st:store_record (eqtype.Equality.sort hf)) p vs ts r es a z addr :
      nth_error (s_funcs st) addr=Some (FC_func_native (inst p) (Tf (map typeof vs) (sigs r)) ts es) ->
      W.reduction h hs st (v_to_e_list vs++[AI_invoke addr]) st (Q.term (start p vs ts r es a z)).
    Proof.
      intros K outer.
      set (f:=N0.frame vs ts (inst p)).
      apply (Flow.join h hs st outer _ st outer [AI_local (arity r) f [AI_basic (BI_block (Tf [] (sigs r)) es)]]).
      - apply Flow.single. rewrite <-signature.
        exact (@r_invoke_native hf h addr _ _ _ ts es _ vs _ _ _ (n_zeros ts) st outer f (inst p) hs
          K eq_refl eq_refl eq_refl eq_refl (map_length _ _) eq_refl eq_refl eq_refl eq_refl).
      - apply Flow.single,r_local,r_simple.
        exact (@rs_block [] es 0 (arity r) [] (sigs r) eq_refl eq_refl eq_refl (signature r)).
    Qed.
  End Semantics.
End Procedures.
