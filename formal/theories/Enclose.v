(* SPDX-License-Identifier: Apache-2.0 *)
(* Reduction in an arbitrary WasmCert label context. Branching to a
   loop reopens that loop in the semantics while hardware keeps its slot. *)
From WAFER Require Export Display.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Enclose.
  Local Open Scope N_scope.
  Module O:=OpenLabel.
  Definition loop l a es := repeat_at l=Some (a,es).
  Lemma constants vs : Flow.code vs []=Flow.stack vs.
  Proof. unfold Flow.code. apply app_nil_r. Qed.
  Lemma leave f r v : T.has v=B.result r ->
    reduce_simple [AI_local (arity r) f (Flow.stack (T.vals v))] (Flow.stack (T.vals v)).
  Proof.
    intro E. rewrite stack_one. apply rs_local_const;[apply T.constant|].
    unfold arity. rewrite <-E. destruct v;reflexivity.
  Qed.
  Lemma split v first l garbage es :
    T.has v=B.result (target l) ->
    reduce_simple
      [AI_label (arity (target l)) (again l)
        (plug first (Flow.code (T.vals v++garbage) (BI_br (length first)::es)))]
      (Flow.stack (T.vals v)++again l).
  Proof.
    intro E. destruct (escape v first garbage es (BI_br (length first))) as [lh H].
    unfold arity. rewrite stack_one,H,<-E. apply T.branch.
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma labels st f xs st' g ys ls :
      plus st f xs st' g ys -> plus st f (plug ls xs) st' g (plug ls ys).
    Proof.
      revert xs ys. induction ls;intros xs ys K;[exact K|].
      apply IHls. now apply Flow.extend,Flow.label.
    Qed.
    Lemma frame st f xs st' g ys ls r caller :
      plus st f xs st' g ys ->
      plus st caller (activation f r ls xs) st' caller (activation g r ls ys).
    Proof. intro K. apply Flow.local,Flow.label,labels,K. Qed.
    Lemma maybe st f xs st' g ys ls r caller :
      many st f xs st' g ys ->
      many st caller (activation f r ls xs) st' caller (activation g r ls ys).
    Proof.
      intros [[-> [-> ->]]|R];[left;now repeat split|right;now apply frame].
    Qed.
    Lemma unwind st f ls :
      many st f (plug ls [AI_trap]) st f [AI_trap].
    Proof.
      induction ls using rev_ind;[left;now repeat split|]. right.
      rewrite plug_app. cbn [plug]. unfold wrap.
      eapply Flow.after;[apply Flow.extend|apply Flow.drop_trap].
      eapply Flow.before;[|apply Flow.trapped_label].
      destruct IHls as [[_ [_ E]]|J].
      - rewrite E. left. now repeat split.
      - right. now apply Flow.label.
    Qed.
    Lemma fault st f xs ls r caller :
      plus st f xs st f [AI_trap] ->
      plus st caller (activation f r ls xs) st caller [AI_trap].
    Proof.
      intro K. eapply Flow.join;[apply Flow.local|apply Flow.trapped_local].
      eapply Flow.join;[apply Flow.label|apply Flow.trapped_label].
      eapply Flow.after;[apply labels;exact K|apply unwind].
    Qed.
    Lemma end_label st f l vs :
      plus st f (wrap l (Flow.code vs [])) st f (Flow.code (vs++saved l) (tail l)).
    Proof.
      rewrite Flow.resume,constants. apply Flow.extend,Flow.simple.
      rewrite Flow.reverse. apply CloseLabel.reduces.
    Qed.
    Lemma branch st f l first v garbage es :
      repeat_at l=None -> T.has v=B.result (target l) ->
      plus st f (wrap l (plug first (Flow.code (T.vals v++garbage) (BI_br (length first)::es))))
        st f (Flow.code (T.vals v++saved l) (tail l)).
    Proof.
      intros R E. rewrite (Flow.resume _ (saved l)). apply Flow.extend,Flow.simple.
      pose proof (split v first l garbage es E) as H.
      assert (A:again l=[]) by (unfold again;now rewrite R).
      rewrite A,app_nil_r in H. rewrite A. exact H.
    Qed.
    Lemma restart st f l a body first garbage es :
      repeat_at l=Some (a,body) ->
      plus st f (wrap l (plug first (Flow.code garbage (BI_br (length first)::es))))
        st f (wrap l (Flow.code [] body)).
    Proof.
      intro R. assert (A:target l=None) by (unfold target,looping;now rewrite R).
      unfold wrap. apply Flow.extend. eapply Flow.join.
      - apply Flow.simple. exact (split None first l garbage es ltac:(now rewrite A)).
      - rewrite A. unfold again. rewrite R. apply Flow.simple.
        pose proof (O.reduces B.Repeat (result l) body []) as H. destruct (result l);exact H.
    Qed.

    Lemma function_end st f r caller v :
      T.has v=B.result r ->
      plus st caller (activation f r [] (Flow.code (T.vals v) []))
        st caller (Flow.stack (T.vals v)).
    Proof.
      intro X. rewrite constants. eapply Flow.join;[|apply Flow.simple;exact (leave f r v X)].
      apply Flow.local,Flow.simple. unfold inside,implicit. cbn [plug].
      rewrite Flow.reverse. apply CloseLabel.reduces.
    Qed.
    Lemma function_jump st f r caller ls v garbage es :
      T.has v=B.result r ->
      plus st caller
        (activation f r ls (Flow.code (T.vals v++garbage) (BI_br (length ls)::es)))
        st caller (Flow.stack (T.vals v)).
    Proof.
      intro X. eapply Flow.join;[|apply Flow.simple;exact (leave f r v X)].
      apply Flow.local,Flow.simple. exact (Display.leave _ _ _ _ _ X).
    Qed.
    Lemma open_block st f k ty body other :
      plus st f (O.init k ty body other) st f (O.label_body k ty body other).
    Proof.
      pose proof (O.reduces k ty body other) as H.
      destruct k;[now apply Flow.simple|now apply Flow.simple|].
      destruct H as [R Q]. eapply Flow.join;apply Flow.simple;eassumption.
    Qed.
  End Semantics.
End Enclose.
