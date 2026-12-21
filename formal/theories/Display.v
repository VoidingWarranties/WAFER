(* SPDX-License-Identifier: Apache-2.0 *)
(* Suspended operand segments and structured continuations, innermost
   first. The implicit function label lives in the frame, never in an
   additional hardware label slot. *)
From WAFER Require Export Zones MoveTop.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Module Display.
  Local Open Scope N_scope.
  Module S:=StackTypes.
  Module B:=BlockStart.
  Module T:=MoveTop.
  Module Z:=Zones.
  Definition arity ty:=N.to_nat (flag (B.result ty)).
  Definition sigs:=B.types.
  Record mark:=Mark {
    saved:list value;
    result:option value_type;
    repeat_at:option (Reader.cursor*list basic_instruction);
    ending:Reader.cursor;
    next:Reader.cursor;
    tail:list basic_instruction
  }.
  Definition looping l:=match repeat_at l with Some _=>true|_=>false end.
  Definition target l:=if looping l then None else result l.
  Definition dest l:=match repeat_at l with Some (a,_)=>a|None=>next l end.
  Definition again l:=match repeat_at l with
    | None=>[]
    | Some (_,es)=>[AI_basic (BI_loop (OpenLabel.tf (result l)) es)]
    end.
  Definition closing z ls:=match ls with []=>z|l::_=>ending l end.
  Definition expected r ls:=match ls with []=>r|l::_=>result l end.
  Definition branches r ls:=map (fun l=>sigs (target l)) ls++[sigs r].
  Definition context p f r ls:=environment p f (branches r ls) (sigs r).
  Definition typed p f r ls es ins :=
    be_typing (context p f r ls) es (Tf ins (sigs (expected r ls))).
  Definition suffix p f r z ls a es ins:=
    Z.sequence p a es (closing z ls) /\ typed p f r ls es ins.
  Definition condition p f r z ls l :=
    suffix p f r z ls (next l) (tail l) (S.types (saved l)++sigs (result l)) /\
    match repeat_at l with
    | Some (a,es)=>Z.marker (ending l) 11 (next l) /\
                   suffix p f r z (l::ls) a es []
    | None=>Z.marker (ending l) 11 (next l) \/ exists b,Z.marker (ending l) 5 b
    end.
  Fixpoint well p f r z ls :=
    match ls with
    | []=>Z.end_at z
    | l::ls=>condition p f r z ls l /\ well p f r z ls
    end.
  Definition wrap l inner :=
    Flow.surround (saved l) [AI_label (arity (target l)) (again l) inner] (to_e_list (tail l)).
  Fixpoint plug ls (inner:Flow.expr) :=
    match ls with []=>inner|l::ls=>plug ls (wrap l inner) end.
  Definition implicit r expr:=[AI_label (arity r) [] expr].
  Definition inside r ls expr:=implicit r (plug ls expr).
  Definition activation f r ls expr:=[AI_local (arity r) f (inside r ls expr)].

  Lemma signature ty : length (sigs ty)=arity ty.
  Proof. destruct ty;reflexivity. Qed.
  Lemma value_type_unique v w : sigs v=sigs w -> v=w.
  Proof. destruct v,w;cbn [sigs B.types];congruence. Qed.
  Lemma exact_values vs ty : S.types vs=sigs ty ->
    exists v,vs=T.vals v /\ T.has v=B.result ty.
  Proof.
    destruct ty as [ty|];intro H.
    - destruct (S.singleton vs ty H) as [v [-> _]]. now exists (Some v).
    - apply S.empty in H. now exists None.
  Qed.
  Lemma last_value vs ty pre : S.types vs=pre++sigs ty ->
    exists v garbage,vs=T.vals v++garbage /\ T.has v=B.result ty /\
      S.types (T.vals v)=sigs ty /\ S.types garbage=pre.
  Proof.
    intro E. destruct (S.split _ _ _ E) as [top [rest [-> [U V]]]].
    destruct (exact_values _ _ V) as [v [-> H]]. exists v,rest. auto.
  Qed.
  Lemma shape_context p f g r ls : shape f g -> context p g r ls=context p f r ls.
  Proof. intro E. unfold context,environment. now rewrite E. Qed.
  Lemma shape_suffix p f g r z ls a es ins :
    shape f g -> suffix p f r z ls a es ins -> suffix p g r z ls a es ins.
  Proof. intro K. unfold suffix,typed. now rewrite (shape_context p f g _ _ K). Qed.
  Lemma shape_well p f g r z ls :
    shape f g -> well p f r z ls -> well p g r z ls.
  Proof.
    intro K. induction ls as [|l ls IH];[trivial|].
    intros [[X Y] W]. split;[|now apply IH]. split;[exact (shape_suffix _ _ _ _ _ _ _ _ _ K X)|].
    destruct (repeat_at l) as [[a es]|];[|assumption].
    split;[tauto|]. exact (shape_suffix _ _ _ _ _ _ _ _ _ K (proj2 Y)).
  Qed.
  Lemma destination p f r z l ls : condition p f r z ls l -> Z.valid p (dest l).
  Proof.
    intros [[X _] Y]. unfold dest. destruct (repeat_at l) as [[a es]|].
    - exact (Z.start _ _ _ _ (proj1 (proj2 Y))).
    - exact (Z.start _ _ _ _ X).
  Qed.

  Lemma plug_app first last expr :
    plug (first++last) expr=plug last (plug first expr).
  Proof. revert expr. induction first;intros;[reflexivity|now apply IHfirst]. Qed.
  Lemma wrap_fill l j (lh:lholed j) expr :
    wrap l (lfill lh expr) =
    lfill (LH_rec (rev (saved l)) (arity (target l)) (again l) lh (to_e_list (tail l))) expr.
  Proof. reflexivity. Qed.
  Lemma fill ls vs es expr :
    exists lh:lholed (length ls), plug ls (Flow.surround vs expr es)=lfill lh expr.
  Proof.
    induction ls using rev_ind.
    - exists (LH_base (rev vs) es). reflexivity.
    - rewrite plug_app. destruct IHls as [lh H]. rewrite H.
      replace (length (ls++[x])) with (S (length ls)) by (rewrite app_length;cbn;lia).
      eexists. apply wrap_fill.
  Qed.
  Lemma stack_one v : Flow.stack (T.vals v)=T.values v.
  Proof. destruct v;reflexivity. Qed.
  Lemma escape v ls garbage es op :
    exists lh:lholed (length ls),
      plug ls (Flow.code (T.vals v++garbage) (op::es)) =
        lfill lh (T.values v++[AI_basic op]).
  Proof. rewrite Flow.split,stack_one. apply fill. Qed.
  Lemma returned v f r ls garbage es :
    T.has v=B.result r -> reduce_simple
      (activation f r ls (Flow.code (T.vals v++garbage) (BI_return::es))) (Flow.stack (T.vals v)).
  Proof.
    intro A. destruct (escape v ls garbage es BI_return) as [lh H].
    unfold activation,inside,implicit,arity. rewrite stack_one,H,<-A.
    pose proof (T.returning v _ (LH_rec [] (N.to_nat (flag (T.has v))) [] lh []) f) as E.
    exact E.
  Qed.
  Lemma leave v r ls garbage es :
    T.has v=B.result r -> reduce_simple
      (inside r ls (Flow.code (T.vals v++garbage) (BI_br (length ls)::es))) (Flow.stack (T.vals v)).
  Proof.
    intro A. destruct (escape v ls garbage es (BI_br (length ls))) as [lh H].
    unfold inside,implicit,arity. rewrite stack_one,H,<-A.
    pose proof (T.branch v _ lh []) as E. now rewrite app_nil_r in E.
  Qed.
End Display.
