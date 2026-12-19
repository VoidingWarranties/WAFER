(* SPDX-License-Identifier: Apache-2.0 *)
(* Quota enforcement happens only at an atomic mailbox write.
   If the initial image fits, every accepted write leaves it in
   bounds. No additional capacity test is delegated to guest code. *)
From Sable Require Export TreeBudget TreeFault TreeRoute.
From Coq Require Import List PeanoNat NArith Bool Lia.
Import ListNotations Peripheral.
Module TreeQuota.
  Import TreeArena TreeControl TreeBudget.
  Local Open Scope N_scope.
  Local Opaque active instruction next small usage move Closed.run.
  Section Service.
    Context (gc:policy) (cap:N).
    Local Notation operation:=(store gc cap).
    Local Notation io:=(TreeArena.memory gc).
    Definition memory:=TreeBus.device operation.
    Definition device:=TreePermit.limited true memory.
    Definition denied (a:TreeBus.slots*arena) (q:command):=
      region q=10 /\ address q=0 /\ Peripheral.size q=8%nat /\
      exists b z,move gc (TreeBus.x2 (fst a)) (snd a)=Some (b,z) /\ cap<usage b.
    Lemma raw:TreeFault.partial io memory denied.
    Proof.
      constructor;[reflexivity|]. intros [m a] q v.
      cbn [TreeArena.memory memory TreeBus.device write]. unfold TreeBus.commit.
      destruct (N.eqb_spec (region q) 10);[|now left].
      destruct (TreeBus.mailbox q && (v=?196610)) eqn:B;[|now left].
      destruct (TreeBus.reply m);[now left|].
      unfold store. destruct (move _ _ _) as [[b z]|] eqn:E;[|now left].
      destruct (N.leb_spec (usage b) cap);[now left|].
      right. split;[reflexivity|]. split;[|eexists;reflexivity].
      unfold TreeBus.mailbox in B. rewrite !andb_true_iff,N.eqb_eq,Nat.eqb_eq in B.
      unfold denied. cbn [fst snd]. split;[assumption|]. split;[tauto|]. split;[tauto|].
      exists b,z. now split.
    Qed.
    Lemma protected:TreeFault.partial (TreePermit.limited true io) device denied.
    Proof.
      constructor.
      - intros m q. cbn [device TreePermit.limited read]. now rewrite (TreeFault.reads _ _ _ raw).
      - intros m q v. cbn [device TreePermit.limited write].
        destruct (TreePermit.allowed _ _ _);[exact (TreeFault.writes _ _ _ raw m q v)|now left].
    Qed.
    Definition fits (m:TreeBus.slots*arena):=usage (snd m)<=cap.
    Lemma bounded m q v t:fits m -> write memory m q v=Some t -> fits t.
    Proof.
      destruct m as [s a]. unfold fits. cbn [memory TreeBus.device write snd].
      unfold TreeBus.commit. intro K. destruct (region q=?10).
      - destruct (_ && _);[|discriminate]. destruct (TreeBus.reply s);[discriminate|].
        unfold store. destruct (move _ _ _) as [[b z]|];[|discriminate].
        destruct (N.leb_spec (usage b) cap);[|discriminate]. intro E. injection E as <-. assumption.
      - destruct (TreeBus.put _ _ _);[|discriminate]. intro E. injection E as <-. exact K.
    Qed.
    Lemma route n k a i b:walk gc cap (S n) k a=Some (i,b) ->
      TreeRoute.rows operation k a i b (N.of_nat (S n)).
    Proof.
      revert k a. induction n as [|n IH];intros k a C;cbn [walk] in C.
      all:destruct (active k) eqn:A;[|discriminate];
          destruct (operation _ _) as [[r z]|] eqn:M;[|discriminate];
          destruct (small k z) eqn:B;[|discriminate].
      - rewrite orb_true_r in C. injection C as <- <-.
        exact (TreeRoute.unit_row _ _ _ _ _ A M B).
      - cbn [Nat.eqb andb] in C. rewrite orb_false_r in C.
        destruct (N.eqb_spec (next k z) 0) as [J|J];[discriminate|].
        replace (N.of_nat (S (S n))) with (1+N.of_nat (S n)) by lia.
        exact (TreeRoute.combine _ _ _ _ _ _ _ _ _ J (TreeRoute.unit_row _ _ _ _ _ A M B)
          (IH _ _ C)).
    Qed.
    Lemma replay n a b:accepted gc cap n a b -> TreeRoute.rows operation 0 a 0 b n.
    Proof.
      intros [_ [L W]]. destruct (N.to_nat n) as [|k] eqn:E;[lia|].
      pose proof (route _ _ _ _ _ W) as R. now rewrite <-E,N2Nat.id in R.
    Qed.
    Theorem uncapped k a i b n:TreeRoute.rows operation k a i b n ->
      TreeRoute.rows (move gc) k a i b n.
    Proof.
      induction 1 as [k a z b A M B|k a j t i b n m J T K U L].
      - unfold store in M. destruct (move _ _ _) as [[r w]|] eqn:D;[|discriminate].
        destruct (_<=?_);[|discriminate]. injection M as <- <-.
        exact (TreeRoute.unit_row _ _ _ _ _ A D B).
      - exact (TreeRoute.combine _ _ _ _ _ _ _ _ _ J K L).
    Qed.
    Theorem executes n a b:accepted gc cap n a b ->
      TreeRoute.completed operation a b n /\ TreeRoute.completed (move gc) a b n.
    Proof.
      intro W. pose proof (replay _ _ _ W) as R.
      exact (conj (TreeRoute.run _ _ _ _ R) (TreeRoute.run _ _ _ _ (uncapped _ _ _ _ _ R))).
    Qed.
  End Service.
  Definition engine gc cap a k z:=Closed.run (device gc cap) k
    (TreeRoute.begin_run a) Idle PhysicalState.empty=Some z.
  Definition accident gc cap:=TreeFault.refused (denied gc cap).
  Theorem raw_live gc cap n a b:TreeRoute.rows (move gc) 0 a 0 b n ->
    Restriction.productive (memory gc cap) (TreeRoute.begin_run a) Idle PhysicalState.empty.
  Proof.
    intro T. destruct (TreeRoute.raw _ _ _ _ T) as [z [E _]].
    intro. left. destruct (TreeFault.execute _ _ _ (raw gc cap) _ _ _ _ _ E)
      as [D|[k [y [_ [D _]]]]];eexists _,_; exact D.
  Qed.
  Definition returned (z:Closed.result (TreeBus.slots*arena)) b:=Closed.status z=0 /\ TreeBus.x0 (fst (Closed.state z))=0 /\
    snd (Closed.state z)=b.
  Theorem classified gc cap n a b:TreeRoute.rows (move gc) 0 a 0 b n ->
    exists k z,(k<=S (TreeDelivery.cycles n))%nat /\ engine gc cap a k z /\
      (returned z b \/ accident gc cap z).
  Proof.
    intro T. destruct (TreeRoute.run _ _ _ _ T) as [z [E [S0 [X [Y _]]]]].
    destruct (TreeFault.execute _ _ _ (protected gc cap) _ _ _ _ _ E)
      as [D|[k [y [N [D G]]]]].
    - exists (TreeDelivery.cycles n),z. split;[lia|]. split;[exact D|].
      left. exact (conj S0 (conj X Y)).
    - exists k,y. exact (conj N (conj D (or_intror G))).
  Qed.
  Theorem certified gc cap n a b:accepted gc cap n a b ->
    exists z,engine gc cap a (TreeDelivery.cycles n) z /\ returned z b /\
      N.of_nat (Closed.clocks z)=TreePath.clocks n.
  Proof.
    intro L. destruct (proj1 (executes _ _ _ _ _ L)) as [z [D [G [X [Y H]]]]].
    exists z. exact (conj D (conj (conj G (conj X Y)) H)).
  Qed.
End TreeQuota.
