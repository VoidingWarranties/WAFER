(* SPDX-License-Identifier: Apache-2.0 *)
(* WasmCert passes a partial application of check_single to fold_left.
   It is only called on the immediate children of a structured opcode.
   A proof for those operands suffices. *)
From Sable Require Export TreeData.
From Wasm Require Import datatypes type_checker.
From Coq Require Import List.
Module TreeFold.
  Import Sapling Vine VineFix.
  Definition inside (F:basic_instruction->Prop) i:= match i with
    | BI_block _ es | BI_loop _ es=>Forall F es
    | BI_if _ es fs=>Forall F es /\ Forall F fs
    | _=>True end.
  Lemma nested (F:basic_instruction->Prop):
    (forall i,inside F i -> F i) -> forall i,F i.
  Proof.
    intro H. fix IH 1. intro i. apply H. destruct i;cbn [inside];try exact I.
    all:try split;match goal with |- Forall _ ?l=>
      exact ((fix walk (xs:list basic_instruction):Forall F xs:=
        match xs with nil=>Forall_nil F | cons x ys=>Forall_cons x (IH x) (walk ys) end) l) end.
  Qed.
  Definition ready p s e:=
    forall c x,runs (plain e_checker_type) (check_single c x e)
      (three p (e_t_context c) (e_checker_type x) (e_basic_instruction e) s) p.
  Theorem induct p s:
    (forall e,inside (ready p s) e->ready p s e) ->
    forall c x e,runs (plain e_checker_type) (check_single c x e)
      (three p (e_t_context c) (e_checker_type x) (e_basic_instruction e) s) p.
  Proof. intros H c x e. exact (nested _ H e c x). Qed.
  Definition body:=bind (left (right (right env)))
    (test (left env) (left (right env))
      (app (app (right (right (right (right env)))) (right (left env)))
        (app (app (left (right (right (right (right (right env)))))) (left (right env)))
          (left (left env))))).
  Example source:code_Coq_Lists_List_fold_left=abs (abs (abs body)).
  Proof. reflexivity. Qed.
  Definition partial p s c:=P (abs p) (more (abs (abs p)) (e_t_context c) s).
  Definition base p s c a:=more (abs (abs body)) (partial p s c) a.
  Definition iteration p s c a es x:=
    two body (e_list e_basic_instruction es) (e_checker_type x) (base p s c a).
  Lemma eval_list p s c a es:Forall (ready p s) es ->
    forall x,eval (iteration p s c a es x) body (e_checker_type (fold_left (check_single c) es x)).
  Proof.
    intro H. induction H as [|e es V L IH];intro x;cbn [fold_left].
    - set (r:=iteration p s c a nil x).
      refine (emit (first _ _ _ (second _ _ _ (second _ _ _ (ask r)))) _).
      set (u:=P T r). refine (branch _ _ _ _ _ _ (first _ _ _ (ask u)) _).
      exact (first _ _ _ (second _ _ _ (ask u))).
    - set (r:=iteration p s c a (e::es) x).
      refine (emit (first _ _ _ (second _ _ _ (second _ _ _ (ask r)))) _).
      set (u:=P (e_list e_basic_instruction (e::es)) r).
      refine (branch _ _ _ _ _ _ (first _ _ _ (ask u)) _).
      refine (Sapling.call _ _ _ body _ _ _
        (push (second _ _ _ (second _ _ _ (second _ _ _ (second _ _ _ (ask u)))))
              (second _ _ _ (first _ _ _ (ask u)))) _ (IH (check_single c x e))).
      exact (Sapling.call _ _ _ p _ _ _
        (push (first _ _ _ (second _ _ _ (second _ _ _ (second _ _ _ (second _ _ _ (second _ _ _ (ask u)))))))
          (first _ _ _ (second _ _ _ (ask u))))
        (first _ _ _ (first _ _ _ (ask u)))
        (result _ _ _ _ (V c x))).
  Qed.
  Lemma apply_list {p s c a es x f g h k}
    (H:Forall (ready p s) es)
    (F:eval a f (P (abs (abs p)) s))
    (G:runs (plain e_t_context) c a g)
    (X:runs (plain (e_list e_basic_instruction)) es a h)
    (R:runs (plain e_checker_type) x a k):
    runs (plain e_checker_type) (fold_left (check_single c) es x) a
      (app (app (app code_Coq_Lists_List_fold_left (app f g)) h) k).
  Proof.
    apply computed. rewrite source.
    exact (Sapling.call _ _ _ body _ _ _
      (push (push (lambda _ _) (push F (result _ _ _ _ G))) (result _ _ _ _ X))
      (result _ _ _ _ R) (eval_list _ _ _ a es H x)).
  Qed.
End TreeFold.
