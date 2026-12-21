(* SPDX-License-Identifier: Apache-2.0 *)
(* A positive period in an executable finite store implies arbitrarily
   long acknowledged paths in every corresponding store. This includes
   models that retain the entire history of overwritten locations. *)
From WAFER Require Export Burst Frontier.
From Coq Require Import List NArith Lia.
Import ListNotations PhysicalState Peripheral Burst.
Module RepeatPath.
  Local Open Scope N_scope.
  Section Period.
    Context {A M:Type} (R:A->M->Prop) (io:port M).
    Context (initial base next:frame A).
    Definition repeats:=
      path R io initial base /\ path R io base next /\
      bank next=bank base /\ regs next=regs base /\ elapsed base<elapsed next.
    Definition period:=N.to_nat (elapsed next-elapsed base).
    Definition lead:=N.to_nat (elapsed base-elapsed initial).
    Hypothesis cycle:repeats.
    Lemma positive:(0<period)%nat.
    Proof. destruct cycle as [_ [_ [_ [_ T]]]]. unfold period. lia. Qed.
    Lemma times (k:nat) v:R (bank base) v ->
      exists w es,R (bank base) w /\
        Path.moves io v Idle (regs base) (k*period)%nat es w Idle (regs base).
    Proof.
      revert v. induction k as [|k IH];intros v E.
      - exists v,[]. exact (conj E Path.empty).
      - destruct cycle as [_ [P [B [G _]]]]. destruct (P _ E) as [m [n [ys [F [T D]]]]].
        rewrite B in F. rewrite G in D.
        assert (H:n=period) by (unfold period;lia). subst n.
        destruct (IH _ F) as [w [es [L K]]].
        exists w,(ys++es). exact (conj L (Path.compose D K)).
    Qed.
    Theorem progress k v:R (bank initial) v ->
      exists w es,R (bank base) w /\
        Path.moves io v Idle (regs initial) (lead+k*period)%nat es w Idle (regs base).
    Proof.
      intro E. destruct (proj1 cycle _ E) as [m [n [ys [F [T D]]]]].
      assert (H:n=lead) by (unfold lead;lia). subst n.
      destruct (times k _ F) as [w [es [L K]]].
      exists w,(ys++es). exact (conj L (Path.compose D K)).
    Qed.
    Theorem never v:R (bank initial) v ->
      forall z,~Frontier.observed io v Idle (regs initial) z.
    Proof.
      intros H z K. destruct (progress (Closed.clocks z) _ H) as [w [es [_ L]]].
      pose proof (Frontier.cost _ _ _ _ _ _ _ _ _ _ L K). pose proof positive. nia.
    Qed.
    Theorem active v:R (bank initial) v ->
      forall fuel,Closed.run io fuel v Idle (regs initial)=None.
    Proof.
      intros H fuel. destruct (progress fuel _ H) as [w [es [_ L]]].
      pose proof positive. destruct (Closed.run _ _ _ _ _) eqn:F;[|reflexivity].
      assert (E:forall k,Closed.run io (fuel+k) v Idle (regs initial)=Some r).
      { clear L. revert F. generalize (regs initial) as s. generalize Idle as l.
        clear H. revert r v. induction fuel;intros;[discriminate|].
        cbn [Nat.add Closed.run] in *. destruct (_ && _)%bool;[discriminate|].
        destruct (respond _ _ _ _) as [[d|b c l' v' us]|];try discriminate;auto.
        destruct (Closed.run _ _ _ _ _) eqn:X;[|discriminate].
        erewrite IHfuel by exact X. assumption. }
      pose proof (Path.run _ _ _ _ _ _ _ _ _ L 0%nat) as R0.
      replace (lead+fuel*period+0)%nat with (fuel+(lead+fuel*period-fuel))%nat in R0 by nia.
      rewrite E in R0. discriminate.
    Qed.
  End Period.
End RepeatPath.
