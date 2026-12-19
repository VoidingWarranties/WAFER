(* SPDX-License-Identifier: Apache-2.0 *)
(* A tail-recursive accelerator for the exact evaluator profile.
   It evaluates one mailbox command per iteration. A successful
   result includes the exact number of operations and their verdict. *)
From Sable Require Export TreeFinish TreeQuota.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeCompute.
  Import TreeFast TreeControl.
  Local Open Scope N_scope.
  Section Evaluator.
    Context (p:policy) (cap:N).
    Local Notation walk:=(TreeBudget.walk (choose p) cap).
    Fixpoint run fuel k a:option (nat*state):=match fuel with
      | O=>None
      | S n=>if active k then
        match limit p cap (instruction k) a with
        | Some (b,z)=>if small k z then
          let j:=next k z in if j=?0 then Some (n,b) else run n j b
          else None
        | None=>None end
        else None end.
    Lemma reaches fuel k a r t:run fuel k a=Some (r,t) ->
      forall b,indexed a b -> (r<fuel)%nat /\
        exists d,walk (fuel-r)%nat k b=Some (0,d) /\ indexed t d.
    Proof.
      revert k a. induction fuel as [|n IH];intros k a H b A;[discriminate|].
      cbn [run] in H. destruct (active k) eqn:K;[|discriminate].
      pose proof (bounded p cap (instruction k) _ _ A) as V.
      destruct (limit _ _ _ _) as [[v z]|];[|discriminate].
      destruct (TreeBudget.store _ _ _ _) as [[u w]|] eqn:B;[|contradiction].
      destruct V as [D E]. cbn [fst snd] in D,E. subst w.
      destruct (small k z) eqn:Z;[|discriminate].
      destruct (N.eqb_spec (next k z) 0) as [J|J].
      - injection H as <- <-. split;[lia|]. exists u. split;[|exact D].
        replace (S n-n)%nat with 1%nat by lia. cbn [TreeBudget.walk]. now rewrite K,B,Z,J.
      - destruct (IH _ _ H _ D) as [L [d [W T]]]. split;[lia|].
        exists d. split;[|exact T]. replace (S n-r)%nat with (S (n-r)) by lia.
        cbn [TreeBudget.walk]. rewrite K,B,Z,(proj2 (N.eqb_neq _ _) J). exact W.
    Qed.
    Lemma completes n k b d:walk (S n) k b=Some (0,d) ->
      forall a fuel,indexed a b -> (S n<=fuel)%nat ->
        exists t,run fuel k a=Some ((fuel-S n)%nat,t) /\ indexed t d.
    Proof.
      revert k b. induction n as [|n IH];intros k b H a [|fuel] A L;try lia.
      all:cbn [TreeBudget.walk] in H;cbn [run];
        destruct (active k);[|discriminate];
        pose proof (bounded p cap (instruction k) _ _ A) as V;
        destruct (TreeBudget.store _ _ _ _) as [[u w]|] eqn:B;[|discriminate];
        destruct (limit _ _ _ _) as [[v z]|];[|contradiction];
        destruct V as [D E];cbn [fst snd] in D,E;subst w;
        destruct (small k z);[|discriminate].
      - rewrite orb_true_r in H. injection H as J <-. rewrite J. exists v. replace (S fuel-1)%nat with fuel by lia. now split.
      - cbn [Nat.eqb andb] in H. rewrite orb_false_r in H.
        destruct (_=?0);[discriminate|]. apply IH with u;try assumption;lia.
    Qed.
  End Evaluator.
  Section Measurement.
    Context (p:policy) (cap:N) (xs:list N) (n:N) (ys:list N).
    Local Notation gc:=(choose p).
    Local Notation a:=(TreeInit.start xs n ys).
    Local Notation accept:=(fun k b=>TreeBudget.accepted gc cap k a b).
    Local Notation result:=(Request.prepare (xs,n,ys)).
    Local Opaque TreeInit.start TreeFast.load TreeFast.usage TreeArena.usage
      TreeFinish.restore Request.prepare TreeStage.output.
    Definition scan fuel:=
      let first:=load a in
      if usage first<=?cap then
        match run p cap fuel 0 first with
        | Some (r,t)=>option_map (fun ws=>(N.of_nat (fuel-r),ws))
            (TreeStage.output (TreeFinish.restore t))
        | None=>None end
      else None.
    Hypothesis X:TreeInit.input xs n ys.
    Lemma record k b t:accept k b -> indexed t b ->
      TreeStage.output (TreeFinish.restore t)=Some result.
    Proof.
      intros E I. destruct (TreeBudget.profile xs n ys a
        (proj1 (TreeInit.certified _ _ _ X))) as [count [z [_ [_ [_ [_ M]]]]]].
      rewrite (TreeFinish.exact _ _ I),(TreeRead.exact _ _ (proj2 (proj2 (M gc cap) _ _ E))).
      apply TreeStage.complete.
    Qed.
    Theorem exact fuel k ws:scan fuel=Some (k,ws) <->
      k<=N.of_nat fuel /\ ws=result /\ exists b,accept k b.
    Proof.
      unfold scan. rewrite (proj2 (measure _ _ (loaded a))). split.
      - destruct (N.leb_spec (TreeArena.usage a) cap);[|discriminate].
        destruct (run _ _ _ _ _) as [[r t]|] eqn:F;[|discriminate].
        destruct (reaches _ _ _ _ _ _ _ F a (loaded a)) as [L [b [D T]]].
        assert (E:accept (N.of_nat (fuel-r)) b).
        { unfold TreeBudget.accepted. rewrite Nat2N.id. split;[assumption|]. split;[lia|exact D]. }
        rewrite (record _ _ _ E T). intro H0. injection H0 as <- <-.
        split;[lia|]. split;[reflexivity|now exists b].
      - intros [L [-> [b E]]]. pose proof E as [B [P W]].
        rewrite (proj2 (N.leb_le _ _) B).
        remember (N.to_nat k) as z in W. destruct z as [|z];[lia|].
        destruct (completes _ _ _ _ _ _ W _ fuel (loaded a) ltac:(lia)) as [t [F T]].
        rewrite F,(record _ _ _ E T).
        cbn [option_map]. f_equal. f_equal. lia.
    Qed.
    Theorem observed fuel k ws:scan fuel=Some (k,ws) ->
      exists b z,accept k b /\
        TreeQuota.engine gc cap a (TreeDelivery.cycles k) z /\
        TreeQuota.returned z b /\ N.of_nat (Closed.clocks z)=242+704*k /\
        TreeStage.output (TreeRead.restore b)=Some ws.
    Proof.
      intro E. destruct (proj1 (exact _ _ _) E) as [_ [-> [b B]]].
      destruct (TreeQuota.certified _ _ _ _ _ B) as [z [R [C L]]].
      exists b,z. split;[exact B|]. split;[exact R|]. split;[exact C|]. split;[exact L|].
      rewrite <-(TreeFinish.exact _ _ (loaded b)). exact (record _ _ _ B (loaded b)).
    Qed.
  End Measurement.
End TreeCompute.
