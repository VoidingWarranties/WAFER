(* SPDX-License-Identifier: Apache-2.0 *)
(* Every successful path through the protection filter also runs
   unchanged against the unfiltered store. In particular, there is
   no early denial and no dependency on an unproved liveness premise. *)
From WAFER Require Export TreeDelivery.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module TreeReset.
  Import TreeBus TreeControl TreeCut TreePath.
  Local Open Scope N_scope.
  Local Opaque TreeImage.firmware TreeBoot.program Request.prepare BankArray.view
    Closed.run TreeBus.memory TreeBus.model.
  Lemma extends {A} (io:port A) b:PortExtension.extends (TreePermit.limited b io) io id.
  Proof.
    constructor;intros m q;cbn [read write TreePermit.limited id];
      destruct (TreePermit.allowed _ _ _);auto;intros;discriminate.
  Qed.
  Theorem raw s t a:rows 0 s 0 t a ->
    exists w, Closed.run memory (N.to_nat (clocks a)) (begin_run s) Idle PhysicalState.empty=Some w /\
      Closed.status w=0 /\ x0 (fst (Closed.state w))=0 /\
      snd (Closed.state w)=t /\ N.of_nat (Closed.clocks w)=clocks a.
  Proof.
    intro E. destruct (path _ _ _ _ _ E None (conj (or_introl eq_refl) (conj eq_refl eq_refl)))
      as [p [n [es [[_ [_ T]] [P K]]]]].
    pose proof (proj2 (PortExtension.lift model memory id _ _ _ _ _ _ _ _
      (extends memory true) P (safe p))) as U.
    destruct (halted p T) as [H [Z V]].
    pose proof (Burst.halt memory (file_at p) (slots_at p,t) H
      (proj2 (N.ltb_lt (file_at p Status) 256) (ltac:(rewrite Z;lia)))) as F.
    rewrite Z in F. pose proof (Path.completes _ _ _ _ _ _ _ _ _ _ _ U F) as D.
    change (file_at None) with (BankArray.view BankArray.blank) in D.
    rewrite BankArray.zero in D. cbn [entry_cost exit_cost] in K.
    change (N.of_nat n+216=457+a*704) in K.
    assert (L:clocks a=N.of_nat (n+1)) by (unfold clocks;lia).
    rewrite L,Nat2N.id.
    eexists. split;[exact D|]. exact (conj eq_refl (conj V (conj eq_refl eq_refl))).
  Qed.
  Theorem ready xs n ys:
    Restriction.productive memory (TreeDelivery.start xs n ys) Idle PhysicalState.empty.
  Proof.
    destruct (count _ _ _ _ (proj2 (TreeImage.boot xs n ys))) as [a E].
    destruct (raw _ _ _ E) as [w [F _]]. intro. left. eexists _,_. exact F.
  Qed.
End TreeReset.
