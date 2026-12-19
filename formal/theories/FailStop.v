(* SPDX-License-Identifier: Apache-2.0 *)
(* Restricting the device cannot introduce an internal deadlock.
   A refused boundary transfer finishes in exactly two active clocks,
   including the sampling edge for the latched status. *)
From Sable Require Export Protection.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module FailStop.
  Local Open Scope N_scope.
  Local Opaque observe tick.
  Section Device.
    Context {M:Type} (io:port M) (boot:bool).
    Local Notation dev:=(Protection.limited boot io).
    Definition denied m l w q:=enabled w=true /\
      respond dev m l w=Some (Drive 0 3 Idle m [Failed q]) /\
      ((Protection.allowed boot false q=false /\ exists t v,read io m q=Some (t,v)) \/
       (Protection.allowed boot true q=false /\ exists v t,write io m q v=Some t)).
    Lemma recheck m l w r : respond io m l w=Some r ->
      respond dev m l w=Some r \/ exists q,denied m l w q.
    Proof.
      destruct w as [[b f] oe]. unfold denied,respond.
      destruct ((oe=?252) && (b<?256));[|discriminate].
      destruct l as [|h k bs|q|xs|q bs];cbv zeta;intros E;try (left;exact E).
      - destruct ((f=?20) && (b=?0)) eqn:B;[|discriminate].
        unfold begin_read in *. cbn [Protection.limited read].
        destruct (Protection.allowed boot false q) eqn:C;[now left|].
        destruct (read io m q) as [[u x]|] eqn:D;[|now left].
        apply andb_true_iff in B as [F _]. apply N.eqb_eq in F;subst f.
        right. exists q. split;[reflexivity|]. split;[reflexivity|]. left. eauto.
      - destruct (N.eqb_spec f 4) as [->|F];[|discriminate].
        unfold put_byte in *. cbv zeta in *.
        match type of E with (if ?t then _ else _)=_=>destruct t end;[|now left].
        cbn [Protection.limited write].
        destruct (Protection.allowed boot true q) eqn:C;[now left|].
        match type of E with context [write io m q ?x]=>destruct (write io m q x) eqn:D end;
          [|now left].
        right. exists q. split;[reflexivity|]. split;[reflexivity|]. right. eauto.
    Qed.
    Local Opaque respond.
    Lemma abort m l s q :
      enabled (observe s) && negb (Closed.valid s)=false -> denied m l (observe s) q ->
      Closed.run dev 2 m l s=Some (Closed.prefix [Failed q] (Closed.finish m 10)).
    Proof.
      intros V [B [E _]]. cbn [Closed.run]. rewrite V,E,B in *.
      apply negb_false_iff,Closed.active_ok in V.
      destruct (PhysicalState.fault s (Cycle.pads 0 3) V eq_refl eq_refl eq_refl) as [H K].
      rewrite (BusStep.status _ H),K. reflexivity.
    Qed.
    Definition refused m l s z :=
      exists n log u t a q,Path.moves dev m l s n log u t a /\
        Path.moves io m l s n log u t a /\
        enabled (observe a) && negb (Closed.valid a)=false /\
        denied u t (observe a) q /\
        z=Path.add n log (Closed.prefix [Failed q] (Closed.finish u 10)).
    Lemma outcome m l s z : refused m l s z ->
      Closed.status z=10 /\ exists q,In (Failed q) (Closed.log z).
    Proof.
      intros [n [log [u [t [a [q [_ [_ [_ [_ ->]]]]]]]]]].
      split;[reflexivity|]. exists q. cbn [Path.add Closed.prefix Closed.log].
      apply in_or_app. right. now left.
    Qed.
    Lemma immediate m l s q :
      enabled (observe s) && negb (Closed.valid s)=false -> denied m l (observe s) q ->
      refused m l s (Closed.prefix [Failed q] (Closed.finish m 10)).
    Proof.
      intros V D. exists O,[],m,l,s,q. split;[apply Path.empty|]. split;[apply Path.empty|].
      now repeat (split;[assumption|]).
    Qed.
    Lemma prior m l s n es u t a z :
      Path.moves dev m l s n es u t a -> Path.moves io m l s n es u t a ->
      refused u t a z -> refused m l s (Path.add n es z).
    Proof.
      intros P Q [k [log [v [r [b [q [A [B [C [D ->]]]]]]]]]].
      exists (n+k)%nat,(es++log),v,r,b,q.
      split;[exact (Path.compose P A)|]. split;[exact (Path.compose Q B)|].
      split;[exact C|]. split;[exact D|].
      unfold Path.add. cbn [Closed.state Closed.status Closed.log Closed.clocks].
      now rewrite app_assoc,Nat.add_assoc.
    Qed.
    Lemma stopped m l s z : refused m l s z ->
      exists k,Closed.run dev k m l s=Some z.
    Proof.
      intros [n [log [u [t [a [q [P [_ [V [D ->]]]]]]]]]].
      exists (n+2)%nat. exact (Path.completes _ _ _ _ _ _ _ _ _ _ _ P (abort _ _ _ _ V D)).
    Qed.
    Lemma path m l s n es u t a :
      Path.moves io m l s n es u t a ->
      Path.moves dev m l s n es u t a \/ exists z,refused m l s z.
    Proof.
      intro H. induction H.
      - left. apply Path.empty.
      - destruct (recheck _ _ _ _ H0) as [Y|[q D]].
        + left. eapply Path.edge;[exact H|exact Y|exact H1].
        + right. eexists. exact (immediate _ _ _ _ H D).
      - destruct IHmoves1 as [P|F];[|now right].
        destruct IHmoves2 as [Q|[z F]].
        + left. exact (Path.compose P Q).
        + right. eexists. exact (prior _ _ _ _ _ _ _ _ _ P H F).
    Qed.
    Lemma end_of_run k m l s z :
      Closed.run io k m l s=Some z ->
      Closed.run dev k m l s=Some z \/ exists w,refused m l s w.
    Proof.
      revert m l s z. induction k as [|k IH];intros m l s z;[discriminate|].
      cbn [Closed.run]. destruct (_ && _) eqn:V;[discriminate|].
      destruct (respond _ _ _ _) as [[n|b c t u es]|] eqn:R;[| |discriminate].
      - rewrite (proj2 (Restriction.stop _ dev _ _ _ _ R)). auto.
      - destruct (recheck _ _ _ _ R) as [Y|[q D]];[|intros;right;eexists;exact (immediate _ _ _ _ V D)].
        rewrite Y. destruct (Closed.run io k _ _ _) as [w|] eqn:T;[|discriminate].
        intro E. injection E as <-. destruct (IH _ _ _ _ T) as [F|[a F]].
        + rewrite F. now left.
        + right. eexists. eapply prior;[eapply Path.edge;[exact V|exact Y|reflexivity]|
            eapply Path.edge;[exact V|exact R|reflexivity]|exact F].
    Qed.
    Theorem progress m l s :
      Restriction.productive io m l s -> Restriction.productive dev m l s.
    Proof.
      intros P d. destruct (P d) as [[k [z T]]|[n [es [u [t [a [B H]]]]]]].
      - left. destruct (end_of_run _ _ _ _ _ T) as [F|[w F]];[eauto|].
        destruct (stopped _ _ _ _ F) as [j K]. now exists j,w.
      - destruct (path _ _ _ _ _ _ _ _ H) as [Y|[w F]].
        + right. exists n,es,u,t,a. auto.
        + left. destruct (stopped _ _ _ _ F) as [j K]. now exists j,w.
    Qed.
    Theorem compare m l s z :
      Restriction.productive io m l s -> Frontier.observed dev m l s z ->
      Frontier.observed io m l s z \/ refused m l s z.
    Proof.
      intros P V.
      assert (F:forall w,refused m l s w -> refused m l s z).
      { intros w H. destruct (stopped _ _ _ _ H) as [k K].
        now rewrite (Frontier.decided _ _ _ _ _ V _ _ K). }
      destruct (P (Closed.clocks z)) as [[k [w T]]|[n [es [u [t [a [B H]]]]]]].
      - destruct (end_of_run _ _ _ _ _ T) as [D|[r X]];[|right;exact (F _ X)].
        left. rewrite (Frontier.decided _ _ _ _ _ V _ _ D).
        destruct V as [b [ps [G _]]]. exists b,(Closed.drive io k (fun _=>O) m l s).
        split;[exact G|exact (Closed.realizable _ _ _ _ _ _ T _ _ G)].
      - destruct (path _ _ _ _ _ _ _ _ H) as [D|[w X]];[|right;exact (F _ X)].
        pose proof (Frontier.cost _ _ _ _ _ _ _ _ _ _ D V). lia.
    Qed.
  End Device.
  Lemma responsive {M} (io:port M) m l s : Restriction.productive io m l s ->
    exists r, respond io m l (observe s)=Some r.
  Proof.
    intros H. pose proof (Restriction.safe _ _ _ _ H) as A.
    destruct (H 1%nat) as [[[|k] [z T]]|[n [es [u [t [a [B P]]]]]]];[discriminate| |].
    - cbn [Closed.run] in T. rewrite A in T.
      destruct (respond _ _ _ _) as [r|] eqn:D;[now exists r|discriminate].
    - destruct (Fragments.uncons _ _ _ _ _ _ _ _ _ P)
        as [[E _]|[x [y [l' [m' [gs [j [qs [[_ D] _]]]]]]]]];[lia|eauto].
  Qed.
End FailStop.
