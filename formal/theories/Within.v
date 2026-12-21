(* SPDX-License-Identifier: Apache-2.0 *)
(* Refinement inside one activation. Non-local control transfers carry
   typed arguments or return values to the call-stack proof. *)
From WAFER Require Export Focus.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Within.
  Local Open Scope N_scope.
  Module H:=History.
  Module Q:=Focus.
  Module P:=StackPut.
  Definition invoke x args addr:=Q.insert x (v_to_e_list args++[AI_invoke addr]).
  Definition bound c x := Q.height c x + H.len (Q.stack x).
  Record request p m s n c x args r : Prop := {
    pending:P.pending (rom p) (mut p) m s (Q.height c x) (rev args++Q.stack x) n c (Q.pc x) Call;
    continuation:Q.waiting p m c x r
  }.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition resolves p (st:store) c addr args r :=
      nth_error (inst_funcs (inst p)) (N.to_nat (c Aux))=Some addr /\
      exists cl,nth_error (s_funcs st) addr=Some cl /\
        @cl_type hf cl=Tf (map typeof args) (sigs r).
    Definition reduction (st:store) expr (st':store) ys :=
      forall outer,plus st outer expr st' outer ys.
    Definition advances (st:store) expr k (st':store) x :=
      reduction st expr st' (Q.term x) \/
      ((Q.rank x<k)%nat /\ forall outer,many st outer expr st' outer (Q.term x)).
    Inductive action p (st:store) m (s:file) r expr (k:nat) : Prop :=
    | resume (st':store) out t x n :
        advances st expr k st' x -> Q.returns x=r ->
        (0<n)%nat -> path (rom p) (mut p) m s n out t ->
        Q.running p st' out t x -> functions st st' ->
        t FP=s FP -> t BP=s BP -> Q.lower m out s ->
        action p st m s r expr k
    | trapped_at n status :
        reduction st expr st [AI_trap] -> (0<n)%nat -> 1<=status<=7 ->
        trapped (rom p) (mut p) m s n status ->
        action p st m s r expr k
    | exhausted n :
        s SP=65535 \/ s CP=32767 -> (0<n)%nat -> trapped (rom p) (mut p) m s n 9 ->
        action p st m s r expr k
    | finish n u b base v garbage :
        reduction st expr st (Flow.stack (T.vals v)) -> S.types (T.vals v)=sigs r ->
        (0<n)%nat -> s FP<=base -> Reader.pc b<>0 ->
        P.pending (rom p) (mut p) m s base (T.vals v++garbage) n u b Return ->
        action p st m s r expr k
    | enter n c x args addr result :
        reduction st expr st (invoke x args addr) -> Q.returns x=r -> (0<n)%nat ->
        request p m s n c x args result -> resolves p st c addr args result ->
        action p st m s r expr k.
    Definition progress p st m s x:=action p st m s (Q.returns x) (Q.term x) (Q.rank x).

    Lemma prepend p st m s r expr k ys j :
      reduction st expr st ys -> action p st m s r ys j -> action p st m s r expr k.
    Proof.
      intros R A. destruct A as [st' out t x n W Y N P U F E B L|n status W N G T0|
         n X N T0|n u b base v garbage W V N F B K|n c x args addr res W X N J M].
      - eapply resume;[|exact Y|exact N|exact P|exact U|exact F|exact E|exact B|exact L].
        left. intro outer. eapply Flow.after;[apply R|].
        destruct W as [W|[_ W]];[right|];apply W.
      - eapply trapped_at;[|exact N|exact G|exact T0]. intro outer.
        eapply Flow.join;[apply R|apply W].
      - exact (exhausted _ _ _ _ _ _ _ _ X N T0).
      - eapply finish;[|exact V|exact N|exact F|exact B|exact K]. intro outer.
        eapply Flow.join;[apply R|apply W].
      - eapply enter;[|exact X|exact N|exact J|exact M]. intro outer.
        eapply Flow.join;[apply R|apply W].
    Qed.

    Lemma primitive p st m s r z f ls a op b es vs :
      Q.running p st m s (Q.Point f r z ls vs a (op::es)) ->
      Primitive.parse a=Some (op,b) ->
      Z.sequence p b es (closing z ls) ->
      progress p st m s (Q.Point f r z ls vs a (op::es)).
    Proof.
      intros U E X. pose proof (Q.frame _ _ _ _ _ U) as A.
      destruct U as [O [J [[F K [_ W] L] G]]].
      cbn [Q.fn Q.returns Q.scopes Q.pc Q.stop Q.body Q.stack Q.height] in *.
      destruct (S.front _ _ _ _ _ W) as [middle [I Y]].
      destruct (Primitive.progress h hs _ _ _ E p st m s f (H.base s f ls)
         vs es (branches r ls) (sigs r) middle A G I)
        as [st' out t g ws n R V N D P [O' J' F' [Loc _]] [M [Cp [Bp [Fp Max]]] B Sh]|
              status n R Z0 N D|n Full N D].
      - eapply (resume _ _ _ _ _ _ _ st' out t (Q.Point g r z ls ws b es) n);
          [|reflexivity|exact N|exact D| |exact B|exact Fp|exact Bp|exact (Q.lower_same _ _ _ _ _ M)].
        + right. split;[cbn [Q.rank Q.body length];lia|].
          intro outer. exact (Enclose.maybe h hs _ _ _ _ _ _ ls r outer R).
        + split;[exact O'|]. split;[exact J'|]. split.
          * constructor;cbn [Q.fn Q.returns Q.scopes Q.pc Q.stop Q.body Q.stack].
            -- exact F'.
            -- exact (shape_well _ _ _ _ _ _ Sh K).
            -- split;[exact X|]. unfold typed. now rewrite V,(shape_context _ _ _ _ _ Sh).
            -- exact (H.survives _ _ _ _ _ _ _ L Fp Bp Cp Sh Loc M).
          * unfold Q.height. cbn [Q.fn Q.pc Q.scopes Q.stack]. now rewrite (H.base_same s t f g ls Fp Sh).
      - eapply trapped_at;[|exact N|exact Z0|exact D].
        intro outer. exact (Enclose.fault _ _ _ _ _ ls r outer R).
      - eapply exhausted;[now left|exact N|exact D].
    Qed.
    Lemma advance p st m s r expr k f z ls vs a es n t out :
      reduction st expr st (activation f r ls (Flow.code vs es)) ->
      (0<n)%nat -> path (rom p) (mut p) m s n out t ->
      objects p st m -> sync s m -> f_inst f=inst p ->
      well p f r z ls -> suffix p f r z ls a es (S.types vs) ->
      H.stored out t f ls -> at_pc (rom p) out t a (H.base s f ls) vs ->
      OpenLabel.context s t -> scratch m out -> Q.lower m out s ->
      action p st m s r expr k.
    Proof.
      intros R N D O L F K W G A [Fp [Bp [Pg M]]] I V.
      eapply (resume _ _ _ _ _ _ _ st out t (Q.Point f r z ls vs a es) n);
        [now left|reflexivity|exact N|exact D| |now split|exact Fp|exact Bp|exact V].
      split;[exact (objects_scratch _ _ _ _ O I)|]. split;[exact (Q.limits _ _ _ _ L Pg M I)|].
      split;[now constructor|]. unfold Q.height. cbn [Q.fn Q.pc Q.scopes Q.stack].
      now rewrite (H.base_same s t f f ls Fp eq_refl).
    Qed.
  End Semantics.
End Within.
