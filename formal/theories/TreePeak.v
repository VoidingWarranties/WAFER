(* SPDX-License-Identifier: Apache-2.0 *)
(* The peak-space test is both necessary and sufficient. A denied
   allocation aborts immediately. Any successful bounded conversation
   contains every row of the unbounded computation, in order. *)
From WAFER Require Export TreeTerminal.
From Coq Require Import List PeanoNat NArith Bool Lia.
Import ListNotations Peripheral.
Module TreePeak.
  Local Open Scope N_scope.
  Import TreeArena TreeControl TreeCut TreePath.
  Local Opaque PhysicalState.tick PhysicalState.observe respond Closed.run
    TreeInit.start move active instruction small next usage.
  Definition clean {M} (io:port M) m l s:=exists z,Frontier.observed io m l s z /\
    Closed.status z<>10.
  Lemma follow {M} (io dev:port M) (P:M->command->Prop) (D:TreeFault.partial io dev P)
    (fits:M->Prop) (B:BoundedPort.invariant dev fits) m l s n es u r t:
    Path.moves io m l s n es u r t ->
    fits m -> clean dev m l s -> fits u /\ clean dev u r t.
  Proof.
    intro W. induction W as [|m l s b c m' l' s' fs V A E|m l s n es m' l' s' j fs v w f H IH T KH].
    - auto.
    - intros K [z [L N]]. destruct (TreeFault.effect _ _ _ D _ _ _ _ A) as [Y|[q [_ [Q F]]]].
      + destruct (Frontier.edge _ _ _ _ _ _ _ _ _ _ _ V Y E L) as [u [O ->]].
        split;[exact (BoundedPort.preserves _ _ _ _ _ _ _ _ _ _ B K Y)|].
        exists u. exact (conj O N).
      + exfalso. rewrite (Frontier.decided _ _ _ _ _ L _ _ (TreeFault.fault _ _ _ _ _ V Q F)) in N.
        now apply N.
    - intros K J. destruct (IH K J) as [K' J']. exact (KH K' J').
  Qed.
  Section Row.
    Context (gc:policy) (cap:N).
    Local Notation dev:=(TreeQuota.device gc cap).
    Local Notation operation:=(TreeBudget.store gc cap).
    Lemma limited:BoundedPort.invariant dev (TreeQuota.fits cap).
    Proof.
      constructor.
      - intros m q u v K. cbn [TreeQuota.device TreePermit.limited read].
        destruct (TreePermit.allowed _ _ _);[|discriminate].
        cbn [TreeQuota.memory TreeBus.device read]. unfold TreeBus.probe.
        destruct (TreeBus.fetch_word _ _);[|discriminate]. intro E. injection E as <- _.
        exact K.
      - intros m q v u K. cbn [TreeQuota.device TreePermit.limited write].
        destruct (TreePermit.allowed _ _ _);[|discriminate]. exact (TreeQuota.bounded _ _ _ _ _ _ K).
    Qed.
    Definition possible o a:=usage a<=cap /\
      clean dev (slots_at o,a) Idle (file_at o).
    Theorem measure k a j b n:TreeRoute.rows (move gc) k a j b n ->
      forall o,at_row o k -> possible o a ->
        TreeBudget.walk gc cap (N.to_nat n) k a=Some (j,b) /\
        exists p,arrived p j /\ possible p b.
    Proof.
      intro W. induction W as [k a z b A M B|k a j u i b h n J _ IH _ KH];intros o D [K Y].
      - destruct (TreeRoute.one _ _ _ _ _ _ D B M) as [n [es [P _]]].
        destruct (follow _ _ _ (TreeQuota.protected gc cap) _ limited _ _ _ _ _ _ _ _ P K Y)
          as [G H].
        change (usage b<=cap) in G. split.
        + change (TreeBudget.walk gc cap 1 k a=Some (next k z,b)).
          cbn [TreeBudget.walk]. unfold TreeBudget.store.
          rewrite A,M,(proj2 (N.leb_le _ _) G),B. now rewrite orb_true_r.
        + exists (after o z). exact (conj (successor _ _ _ D A B) (conj G H)).
      - destruct (IH _ D (conj K Y)) as [E [p [R U]]].
        rewrite N2Nat.inj_add,(TreeBudget.append _ _ _ _ _ _ _ E J).
        exact (KH _ (resume _ _ J R) U).
    Qed.
    Theorem necessary a:usage a<=cap ->
      (exists n b,TreeRoute.rows (move gc) 0 a 0 b n) ->
      clean dev (TreeRoute.begin_run a) Idle PhysicalState.empty ->
      exists n b,TreeBudget.accepted gc cap n a b.
    Proof.
      intros K [n [b T]] H.
      assert (D:possible None a).
      { split;[exact K|]. change (file_at None) with (BankArray.view BankArray.blank).
        rewrite BankArray.zero. exact H. }
      exists n,b. split;[exact K|]. split.
      - enough (X:forall k s i t l,TreeRoute.rows (move gc) k s i t l -> 0<l)
          by exact (X _ _ _ _ _ T).
        intros k s i t l W. induction W;lia.
      - exact (proj1 (measure _ _ _ _ _ T None
          (conj (or_introl eq_refl) (conj eq_refl eq_refl)) D)).
    Qed.
  End Row.
  Theorem exact gc cap xs n ys q rho es ps u m c:
    relates (TreeInit.start xs n ys) (TreeImage.initial xs n ys) ->
    usage (TreeInit.start xs n ys)<=cap ->
    TreeGuardPhase.clean q Handoff.Boot -> Forall TreeGuardStore.bounded es ->
    TreeTerminal.connected gc cap xs n ys q rho es ps u m (Some c) ->
    (TreeTerminal.fits gc cap xs n ys <-> c=0).
  Proof.
    intros R K Q B C. split.
    - destruct (TreeTerminal.completed _ _ _ _ _ R _ _ _ _ _ _ _ Q B C) as [_ [_ [A _]]].
      exact A.
    - intro Z.
      destruct (proj2 (TreeTerminal.execution gc cap _ _ _ R)) as [j [k [z [_ [_ [E _]]]]]].
      destruct (TreeTerminal.response _ _ _ _ _ R q rho es k z E Q B) as [_ [H _]].
      destruct (H _ _ _ _ C) as [_ [_ [Y _]]].
      apply (necessary _ _ _ K).
      + destruct (TreeBudget.profile _ _ _ _ R) as [d [w [_ [_ [_ [_ X]]]]]].
        destruct (proj1 (X gc (usage (TreeInit.start xs n ys)+d)) (N.le_refl _)) as [b D].
        exists d,b. exact (TreeQuota.uncapped _ _ _ _ _ _ _ (TreeQuota.replay _ _ _ _ _ D)).
      + exists z. split;[|congruence]. unfold TreeQuota.engine in E.
        exists Sequential.cleared. eexists. exact (conj GateDialogue.cold
          (Closed.realizable _ _ _ _ _ _ E (fun _=>O) _ GateDialogue.cold)).
  Qed.
End TreePeak.
