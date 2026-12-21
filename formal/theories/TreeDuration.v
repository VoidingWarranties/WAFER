(* SPDX-License-Identifier: Apache-2.0 *)
(* Compact witnesses for the finite profile. The clock estimate is
   justified for the real routed processor behind the tree guard.
   A measured run must make exactly its claimed number of moves. *)
From WAFER Require Export TreeMeter TreeProfile TreeReserve.
From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
Module TreeDuration.
  Import TreeBench.
  Local Open Scope N_scope.
  Local Opaque TreeInit.start TreeArena.usage TreeHandoff.wire TreeGuardRun.output
    TreeGuardRun.latch TreeBoard.observed PowerModel.circuit.
  Local Notation gc:=TreeProfile.collect.
  Local Notation cap:=TreeProfile.cap.
  Section Bytes.
    Context (xs:list N) (n:N) (ys:list N).
    Local Notation input:=(TreeProfile.input xs n ys).
    Local Notation a:=(TreeInit.start xs n ys).
    Local Notation src:=(TreeImage.initial xs n ys).
    Local Notation wire:=(TreeHandoff.wire gc cap xs n ys).
    Local Notation classify:=(TreeStage.decision xs n ys).
    Definition measured k:=
      (7*TreeInit.cost xs ys+7+3*k<=?7*cap) && TreeMeter.halts k src.
    Definition cycle k s es:=
      started s /\
      (exists ps u m,wire s es ps u m (Some 0)) /\
      (forall ps u m c,wire s es ps u m c -> c=Some 0) /\
      (forall ps u m,wire s es ps u m (Some 0) ->
        TreeGuardLink.committed Handoff.Boot u 0 /\
        (forall v,TreeBoard.observed xs n ys m 0=v <-> classify v) /\
        TreeHandoff.result gc cap xs n ys (TreeHandoff.ended s ps u) m 0) /\
      (forall g,(exists v,TreeHandoff.grants gc cap xs n ys s es g v) <->
          classify (TreeStage.Admit g)) /\
      served (TreeDelivery.cycles k) es.
    Hypothesis X:input.
    Lemma bounded k:measured k=true ->
      exists b,TreeBudget.accepted gc cap k a b.
    Proof.
      unfold measured. rewrite andb_true_iff,N.leb_le. intros [B H].
      destruct (TreeMeter.checked _ TreePath.unit_row TreePath.combine _ _ H) as [t T].
      destruct (TreeInit.certified xs n ys (TreeProfile.octets _ _ _ X)) as [R L].
      assert (O:TreeReserve.credit 0=7) by reflexivity.
      destruct (TreeReserve.enough gc cap _ _ _ _ _ T a R ltac:(lia))
        as [b [W _]].
      exists b. exact (conj (proj2 (TreeProfile.start _ _ _ X))
        (conj (TreeBudget.positive _ _ _ _ _ T) W)).
    Qed.
    Theorem physical k:measured k=true ->
      TreeProfile.space xs n ys /\
      (exists z,TreeQuota.engine gc cap a (TreeDelivery.cycles k) z /\
        Closed.status z=0 /\ N.of_nat (Closed.clocks z)=242+704*k) /\
      forall s es,served (TreeDelivery.cycles k) es -> cycle k s es.
    Proof.
      intro H. destruct (bounded k H) as [b B]. split;[now exists k,b|].
      destruct (TreeQuota.certified _ _ _ _ _ B) as [z [E [[Z _] C]]].
      split;[exists z;exact (conj E (conj Z C))|].
      intros s es D. destruct D as [L K].
      pose proof (proj1 (TreeProfile.start _ _ _ X)) as R.
      destruct (TreeTerminal.fair gc cap xs n ys (board (armed s)) (chip (stage s))
        es _ _ E (TreeHandoff.start s) L K) as [U V].
      rewrite Z in U,V. destruct U as [ps [u W]].
      assert (J:forall qs t m,wire s es qs t m (Some 0) ->
        TreeGuardLink.committed Handoff.Boot t 0 /\
        (forall v,TreeBoard.observed xs n ys m 0=v <-> classify v) /\
        TreeHandoff.result gc cap xs n ys (TreeHandoff.ended s qs t) m 0).
      { intros qs t m G. destruct (TreeHandoff.finished gc cap _ _ _ R s es qs t m 0 L G)
          as [_ [Y [[_ [_ [A _]]] P]]]. exact (conj Y (conj (A eq_refl) P)). }
      split;[exact (boot s)|]. split;[now exists ps,u,(Closed.state z)|].
      split;[exact V|]. split;[exact J|]. split;[|now split].
      intro g. split.
      - intros [v [qs [t [m [c [G [A _]]]]]]].
        pose proof (V _ _ _ _ G) as P. injection P as ->.
        exact (proj1 (proj1 (proj2 (J _ _ _ G)) _) A).
      - intro A. exists (approved (TreeHandoff.ended s ps u) (HostModule.file g)).
        exists ps,u,(Closed.state z),0. split;[exact W|]. split;[|reflexivity].
        exact (proj2 (proj1 (proj2 (J _ _ _ W)) _) A).
    Qed.
  End Bytes.
End TreeDuration.
