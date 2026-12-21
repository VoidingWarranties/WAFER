(* SPDX-License-Identifier: Apache-2.0 *)
(* The typed label index determines either an ordinary record or the
   implicit function label, including at depth zero. *)
From WAFER Require Export Jump.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Depth.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Lemma split r ls j ts :
    nth_error (branches r ls) j=Some ts ->
    (j=length ls /\ ts=sigs r) \/
      exists first l last,ls=first++l::last /\ j=length first /\ ts=sigs (target l).
  Proof.
    unfold branches. intro E. destruct (Nat.lt_ge_cases j (length ls)) as [M|M].
    - right. rewrite nth_error_app1,nth_error_map in E by now rewrite map_length.
      destruct (nth_error ls j) as [l|] eqn:L;[|discriminate]. injection E as <-.
      destruct (nth_error_split _ _ L) as [first [last [K U]]].
      now exists first,l,last.
    - left. rewrite nth_error_app2,map_length in E by now rewrite map_length.
      destruct (j-length ls)%nat as [|k] eqn:T0.
      + inversion E;subst. split;[lia|reflexivity].
      + destruct k;discriminate.
  Qed.
  Lemma index p f r ls j ts :
    plop2 (context p f r ls) j ts=true -> nth_error (branches r ls) j=Some ts.
  Proof. intro H0. exact (ssrbool.elimT eqtype.eqP H0). Qed.
  Lemma selected (js:list nat) f i j :
    seq.all f js=true -> nth_error js i=Some j -> f j=true.
  Proof.
    revert i. induction js as [|a js IH];intros [|i] H0 E;try discriminate.
    - apply andb_true_iff in H0. inversion E;subst. tauto.
    - apply andb_true_iff in H0. eapply IH;[exact (proj2 H0)|exact E].
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Theorem jump p st m s f r z ls j vs pre ts es n u b k :
      objects p st m -> sync s m -> f_inst f=inst p ->
      well p f r z ls -> H.stored m s f ls ->
      S.types vs=pre++ts -> plop2 (context p f r ls) j ts=true ->
      P.pending (rom p) (mut p) m s (H.base s f ls) vs n u b Branch ->
      u Aux=N.of_nat j -> Reader.pc b<>0 ->
      W.action h hs p st m s r (activation f r ls (Flow.code vs (BI_br j::es))) k.
    Proof.
      intros A U F K L Y I E X D.
      destruct (split _ _ _ _ (index _ _ _ _ _ _ I)) as [[-> ->]|[first [l [last [-> [-> ->]]]]]].
      - destruct (last_value _ _ _ Y) as [v [garbage [-> [B0 [T0 _]]]]].
        pose proof (H.depth _ _ _ _ L) as N. unfold H.len in N.
        pose proof (BranchJump.returned _ _ _ _ _ _ _ _ _ E ltac:(lia)
          ltac:(unfold BranchJump.depth;lia)) as P0.
        eapply W.finish;[|exact T0| | |exact D|exact P0].
        + intro outer. exact (Enclose.function_jump h hs st f r outer ls v garbage es B0).
        + lia.
        + unfold H.base,anchor. lia.
      - destruct (last_value _ _ _ Y) as [v [garbage [-> [B0 [T0 _]]]]].
        destruct (repeat_at l) as [[a body]|] eqn:R.
        + assert (v=None).
          { unfold target,looping in B0. rewrite R in B0. destruct v;[discriminate|reflexivity]. }
          subst v. exact (Jump.restart h hs p st m s f r z first l last a body garbage es n u b k A U F K L E X R).
        + exact (Jump.leave h hs p st m s f r z first l last v garbage es n u b k A U F K L E X R B0 T0).
    Qed.

    Theorem direct p st m s f r z ls vs a j b es :
      Access.immediate a 12 j b ->
      Q.running p st m s (Q.Point f r z ls vs a (BI_br j::es)) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_br j::es)).
    Proof.
      intros [c [E X]]. intros [A [J [[F K [_ Y] L] G]]].
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply Break_typing in I. destruct I as [ts [pre [_ [Z0 T0]]]].
      destruct (BranchPrefix.direct _ (mut p) _ _ _ _ _ _ _ _ G E X)
        as [ev [u [_ [D R]]]].
      exact (jump p st m s f r z ls j vs pre ts es _ _ _ _ A J F K L T0 Z0 D R
        (BranchTable.nonzero _ _ _ X)).
    Qed.
    Theorem return_now p st m s f r z ls vs a b es :
      Zones.marker a 15 b ->
      Q.running p st m s (Q.Point f r z ls vs a (BI_return::es)) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_return::es)).
    Proof.
      intro E. intros [A [J [[F K [_ Y] L] G]]].
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply Return_typing in I. destruct I as [ts [pre [T0 R]]].
      change (Some (sigs r)=Some ts) in R. injection R as <-.
      destruct (last_value vs r pre T0) as [v [garbage [-> [D [M _]]]]].
      destruct (CloseLabel.returning _ (mut p) _ _ _ _ _ _ _ G E (or_introl eq_refl)) as [u Q0].
      unfold W.progress. eapply W.finish;[|exact M| | |exact (Z.forward _ _ _ E)|exact Q0].
      - intro outer. apply Flow.simple. exact (returned v f r ls garbage es D).
      - lia.
      - unfold H.base,anchor. lia.
    Qed.

    Lemma decide st f r ls rest v op es j :
      reduce_simple [MemoryStep.const (VAL_int32 v);AI_basic op] [AI_basic (BI_br j)] ->
      W.reduction h hs st (activation f r ls (Flow.code (VAL_int32 v::rest) (op::es))) st
        (activation f r ls (Flow.code rest (BI_br j::es))).
    Proof.
      intros R outer. apply Enclose.frame. unfold Flow.code. rewrite Flow.cons,<-app_assoc.
      exact (Flow.extend h hs _ _ _ _ _ _ rest (to_e_list es) (Flow.simple _ _ _ _ _ _ R)).
    Qed.
    Theorem conditional p st m s f r z ls vs a j b es :
      Access.immediate a 13 j b -> Z.sequence p b es (closing z ls) ->
      Q.running p st m s (Q.Point f r z ls vs a (BI_br_if j::es)) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_br_if j::es)).
    Proof.
      intros [c [E X]] Seq. intros [A [J [[F K [_ Y] L] G]]].
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply Br_if_typing in I. destruct I as [pre [ts [T0 [D [_ Z0]]]]].
      destruct (S.i32 vs middle D) as [v [rest [-> B0]]].
      destruct (BranchPrefix.conditional _ (mut p) _ _ _ _ _ _ _ _ _ G E X)
        as [R [ev [u [_ [Q0 V]]]]].
      destruct (BranchPrefix.zero v).
      - destruct (P.reached _ _ _ _ _ _ _ _ _ Q0) as [N [At [C _]]].
        eapply (W.advance h hs _ _ _ _ _ _ _ f z ls rest b es);
          [| |exact N|exact A|exact J|exact F|exact K| | |exact At|now apply OpenLabel.core|apply scratch_refl|apply Q.reflexive].
        + intro outer. apply Enclose.frame.
          exact (Flow.instruction h hs st f [VAL_int32 v] (BI_br_if j) st f [] rest es
             (Flow.simple h hs st f _ _ R)).
        + lia.
        + rewrite B0. now split.
        + destruct C as [Cp [Fp [Bp _]]].
          apply (H.move _ _ _ _ _ _ L Fp Bp Cp);reflexivity.
      - unfold W.progress. eapply (W.prepend h hs _ _ _ _ _ _ _ _ 0).
        + exact (decide st f r ls rest v (BI_br_if j) es j R).
        + exact (jump p st m s f r z ls j rest pre ts es _ _ _ _ A J F K L
            (eq_trans B0 T0) Z0 Q0 V (BranchTable.nonzero _ _ _ X)).
    Qed.
    Theorem table p st m s f r z ls vs a js d b es :
      Z.table a js d b ->
      Q.running p st m s (Q.Point f r z ls vs a (BI_br_table js d::es)) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_br_table js d::es)).
    Proof.
      intros [c [u [E [X U0]]]]. intros [A [J [[F K [_ Y] L] G]]].
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply Br_table_typing in I. destruct I as [pre [ts [T0 G0]]].
      destruct (S.top_i32 vs pre ts T0) as [v [rest [-> B0]]].
      destruct (BranchTable.dispatch _ (mut p) _ _ _ _ _ _ _ _ _ _ _ G E X U0)
        as [R [n [t [w [_ [Q0 [V N]]]]]]].
      pose proof (selected (js++[d]) _ _ _ G0 (proj1 (BranchTable.select js v d))) as Z0.
      apply andb_true_iff in Z0.
      unfold W.progress. eapply (W.prepend h hs _ _ _ _ _ _ _ _ 0).
      - exact (decide st f r ls rest v (BI_br_table js d) es _ R).
      - exact (jump p st m s f r z ls _ rest pre ts es _ _ _ _ A J F K L B0 (proj2 Z0) Q0 V N).
    Qed.
  End Semantics.
End Depth.
