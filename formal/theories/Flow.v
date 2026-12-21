(* SPDX-License-Identifier: Apache-2.0 *)
(* Lifting principal WasmCert reductions through the untouched operand
   prefix and control context. Nonempty reductions witness progress. *)
From WAFER Require Export MemoryStep.
From Coq Require Import List Relations Relation_Operators Lia.
Import ListNotations.
Module Flow.
  Definition expr := list administrative_instruction.
  Definition lit := MemoryStep.const.
  Definition stack (vs:list value) : expr := map lit (rev vs).
  Definition code (vs:list value) (es:list basic_instruction) :=
    stack vs ++ to_e_list es.
  Definition surround vs (es tail:expr) := stack vs ++ es ++ tail.
  Lemma reverse vs : stack vs = v_to_e_list (rev vs).
  Proof. reflexivity. Qed.
  Lemma cons x vs : stack (x::vs) = stack vs ++ [lit x].
  Proof. unfold stack. cbn [rev]. apply map_app. Qed.
  Lemma app xs ys : stack (xs++ys) = stack ys++stack xs.
  Proof. unfold stack. now rewrite rev_app_distr,map_app. Qed.
  Lemma split xs ys op tail :
    code (xs++ys) (op::tail)=surround ys (stack xs++[AI_basic op]) (to_e_list tail).
  Proof. unfold code,surround. rewrite app,<-!app_assoc. reflexivity. Qed.
  Lemma resume xs ys tail :
    code (xs++ys) tail=surround ys (stack xs) (to_e_list tail).
  Proof. unfold code,surround. now rewrite app,<-app_assoc. Qed.

  Section Host.
    Context {hf:eqtype.Equality.type} (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition one (s:store) f es t g zs := @reduce hf h hs s f es hs t g zs.
    Inductive plus : store -> frame -> expr -> store -> frame -> expr -> Prop :=
      | single s f es t g zs : one s f es t g zs -> plus s f es t g zs
      | join s f es t g zs u k xs : plus s f es t g zs -> plus t g zs u k xs -> plus s f es u k xs.
    Definition many s f es t g zs := (s=t /\ f=g /\ es=zs) \/ plus s f es t g zs.

    Theorem sound s f es t g zs :
      plus s f es t g zs ->
      @reduce_trans hf h (hs,s,f,es) (hs,t,g,zs).
    Proof.
      intro P. induction P.
      - apply rt_step. exact H.
      - eapply rt_trans;eassumption.
    Qed.
    Lemma simple s f es zs : reduce_simple es zs -> plus s f es s f zs.
    Proof. intro R. now apply single,r_simple. Qed.
    Lemma after s f es t g zs u k xs :
      plus s f es t g zs -> many t g zs u k xs -> plus s f es u k xs.
    Proof. intros A [[-> [-> ->]]|B];[exact A|eapply join;eassumption]. Qed.
    Lemma before s f es t g zs u k xs :
      many s f es t g zs -> plus t g zs u k xs -> plus s f es u k xs.
    Proof. intros [[-> [-> ->]]|B] A;[exact A|eapply join;eassumption]. Qed.
    Lemma lift s f es t g zs n (ctx:lholed n) :
      plus s f es t g zs -> plus s f (lfill ctx es) t g (lfill ctx zs).
    Proof.
      intro P. induction P.
      - apply single. exact (r_label H eq_refl eq_refl).
      - eapply join;eassumption.
    Qed.
    Lemma extend s f es t g zs vs tail :
      plus s f es t g zs ->
      plus s f (surround vs es tail) t g (surround vs zs tail).
    Proof. intro P. exact (lift _ _ _ _ _ _ _ (LH_base (rev vs) tail) P). Qed.
    Lemma local s f es t g zs n caller :
      plus s f es t g zs ->
      plus s caller [AI_local n f es] t caller [AI_local n g zs].
    Proof.
      intro P. induction P.
      - apply single. now apply r_local.
      - eapply join;eassumption.
    Qed.
    Lemma label s f es t g zs n cont :
      plus s f es t g zs ->
      plus s f [AI_label n cont es] t g [AI_label n cont zs].
    Proof.
      intro P. pose proof (lift _ _ _ _ _ _ _ (LH_rec [] n cont (LH_base [] []) []) P) as H.
      change (plus s f [AI_label n cont (es++[])] t g [AI_label n cont (zs++[])]) in H.
      now rewrite !app_nil_r in H.
    Qed.
    Lemma instruction s f args op t g result vs tail :
      plus s f (stack args++[AI_basic op]) t g (stack result) ->
      plus s f (code (args++vs) (op::tail)) t g (code (result++vs) tail).
    Proof. rewrite split,resume. apply extend. Qed.
    Lemma drop_trap s f vs tail :
      many s f (surround vs [AI_trap] tail) s f [AI_trap].
    Proof.
      destruct vs as [|x vs].
      - destruct tail as [|e tail];[now left|].
        right. apply simple. eapply rs_trap with (lh:=LH_base [] (e::tail));[discriminate|reflexivity].
      - right. apply simple. eapply rs_trap with (lh:=LH_base (rev (x::vs)) tail);[|reflexivity].
        intro E. apply (f_equal (@length _)) in E. unfold surround,stack in E.
        rewrite !app_length,map_length,rev_length in E. simpl in E. lia.
    Qed.
    Lemma fault s f args op t g vs tail :
      plus s f (stack args++[AI_basic op]) t g [AI_trap] ->
      plus s f (code (args++vs) (op::tail)) t g [AI_trap].
    Proof.
      intro P. rewrite split.
      exact (after _ _ _ _ _ _ _ _ _ (extend _ _ _ _ _ _ _ _ P) (drop_trap _ _ _ _)).
    Qed.
    Lemma trapped_label s f n cont :
      plus s f [AI_label n cont [AI_trap]] s f [AI_trap].
    Proof. apply simple,rs_label_trap. Qed.
    Lemma trapped_local s f n caller :
      plus s caller [AI_local n f [AI_trap]] s caller [AI_trap].
    Proof. apply simple,rs_local_trap. Qed.
  End Host.
End Flow.
