(* SPDX-License-Identifier: Apache-2.0 *)
(* Suspend a typed caller at its return address. Arguments remain in
   place at the top of its operand segment for the callee to take over. *)
From WAFER Require Export Links.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module CallSite.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module H:=History.
  Module Q:=Focus.
  Module W:=Within.
  Module P:=StackPut.
  Module G:=Signatures.
  Lemma suspend p m s f r z ls rest top b es n t dest :
    f_inst f=inst p -> well p f r z ls -> H.stored m s f ls ->
    suffix p f r z ls b es (S.types rest++sigs dest) ->
    P.pending (rom p) (mut p) m s (H.base s f ls) (top++rest) n t b Call ->
    W.request p m s n t (Q.Point f r z ls rest b es) (rev top) dest.
  Proof.
    intros F K L U D. pose proof (P.context _ _ _ _ _ _ _ _ _ _ D) as [Cp [Fp [Bp R]]].
    constructor.
    - unfold Q.height. cbn [Q.fn Q.scopes Q.pc Q.stack].
      now rewrite rev_involutive,(H.base_same s t f f ls Fp eq_refl).
    - split.
      + constructor;[exact F|exact K|exact U|].
        apply (H.move _ _ _ _ _ _ L Fp Bp Cp);reflexivity.
      + split;[|split;[exact (P.position _ _ _ _ _ _ _ _ _ _ D)|exact (proj1 (P.normal _ _ _ _ _ _ _ _ _ _ D))]].
        unfold Q.taken,Q.height. cbn [Q.fn Q.scopes Q.stack].
        rewrite (H.base_same s t f f ls Fp eq_refl).
        pose proof (P.stack _ _ _ _ _ _ _ _ _ _ D) as V.
        rewrite (P.height _ _ _ _ _ _ _ _ _ _ D),app_length,Nat2N.inj_add in V.
        refine (proj2 (proj1 (H.stack m (H.base s f ls+H.len rest) top rest) _)).
        unfold H.len. now rewrite (N.add_comm (N.of_nat (length top))),N.add_assoc in V.
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation plus := (Flow.plus h hs).
    Local Notation many := (Flow.many h hs).
    Lemma reduction st f r z ls b op rest top consumed es addr :
      Flow.one h hs st f (Flow.stack consumed++[AI_basic op]) st f [AI_invoke addr] ->
      W.reduction h hs st (activation f r ls (Flow.code (consumed++top++rest) (op::es))) st
        (W.invoke (Q.Point f r z ls rest b es) (rev top) addr).
    Proof.
      intros R outer. unfold W.invoke,Q.insert. cbn [Q.fn Q.returns Q.scopes Q.stack Q.body].
      apply Enclose.frame. rewrite Flow.split.
      replace (Flow.surround rest (v_to_e_list (rev top)++[AI_invoke addr]) (to_e_list es)) with
        (Flow.surround (top++rest) [AI_invoke addr] (to_e_list es)).
      - now apply Flow.extend,Flow.single.
      - unfold Flow.surround. rewrite Flow.app,<-!app_assoc,(Flow.reverse top). reflexivity.
    Qed.
    Theorem direct p st m s f r z ls vs a j b es :
      @Links.linked hf p st -> Access.immediate a 16 j b -> Z.sequence p b es (closing z ls) ->
      Q.running p st m s (Q.Point f r z ls vs a (BI_call j::es)) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_call j::es)).
    Proof.
      intros Links [c [E X]] Seq. intros [A [J [[F K [_ Y] L] G]]].
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply Call_typing in I. destruct I as [pre [ps [rs [_ [N [D ->]]]]]].
      destruct (Links.direct _ _ Links _ _ _ N) as [addr [cl [dest [M [C [T0 ->]]]]]].
      destruct (S.split vs pre ps D) as [top [rest [-> [<- <-]]]].
      rewrite <-F in M. destruct (G.call_direct h hs st f _ (mut p) _ _ _ _ _ _ _ _ _ G E X M)
        as [R [ev [u [_ [P0 V]]]]].
      pose proof (suspend p m s f r z ls rest top b es _ u dest F K L (conj Seq U) P0) as D0.
      unfold W.progress. eapply W.enter;
        [exact (reduction st f r z ls b (BI_call j) rest top [] es addr R)|reflexivity|
         |exact D0|].
      - lia.
      - split;[now rewrite V,Nat2N.id,<-F|]. now exists cl.
    Qed.
    Theorem indirect p st m s f r z ls vs a j b es :
      @Links.linked hf p st -> Z.indirect a j b -> Z.sequence p b es (closing z ls) ->
      Q.running p st m s (Q.Point f r z ls vs a (BI_call_indirect j::es)) ->
      W.progress h hs p st m s (Q.Point f r z ls vs a (BI_call_indirect j::es)).
    Proof.
      intros Links [c [d [E [X Z0]]]] Seq. intros [A [J [[F K [_ Y] L] G]]].
      cbn [Q.fn Q.returns Q.stop Q.scopes Q.stack Q.pc Q.body] in *.
      unfold Q.height in G. cbn [Q.fn Q.scopes] in G.
      destruct (S.front _ _ _ _ _ Y) as [middle [I U]].
      apply Call_indirect_typing in I. destruct I as [ps [rs [pre [Tbl [_ [N [D ->]]]]]]].
      destruct (Links.indirect _ _ Links _ _ _ N) as [M [dest ->]].
      destruct (Links.current _ _ _ _ Links (layout _ _ _ A) F Tbl) as [dict [tab [Y0 [Types Table]]]].
      destruct (S.top_i32 vs pre ps D) as [v [values [-> V]]].
      rewrite <-F in M. destruct (G.call_indirect h hs st f _ (mut p) m s a _ values v j c d b dict tab _
         G E X Z0 Table Types Y0 M) as [ev [_ R]].
      destruct R as [[Trap Fail]|[u [addr [R [P0 [Index [cl [C0 Ty]]]]]]]].
      - assert (K0:W.reduction h hs st (activation f r ls (Flow.code (VAL_int32 v::values)
            (BI_call_indirect j::es))) st [AI_trap]).
        { intro outer. apply Enclose.fault.
          exact (Flow.fault h hs st f [VAL_int32 v] (BI_call_indirect j) st f values es
            (Flow.single _ _ _ _ _ _ _ _ Trap)). }
        unfold W.progress. destruct Fail as [Fail|[Fail|Fail]];
          eapply W.trapped_at;[exact K0| | |exact Fail|exact K0| | |exact Fail|exact K0| | |exact Fail];lia.
      - destruct (S.split values pre ps V) as [top [rest [-> [<- <-]]]].
        pose proof (suspend p m s f r z ls rest top b es _ u dest F K L (conj Seq U) P0) as D0.
        unfold W.progress. eapply W.enter;
          [exact (reduction st f r z ls b (BI_call_indirect j) rest top [VAL_int32 v] es addr R)|reflexivity|
           |exact D0|].
        + lia.
        + split;[now rewrite <-F|]. exists cl. split;[exact C0|]. unfold S.types in M. congruence.
    Qed.
  End Semantics.
End CallSite.
