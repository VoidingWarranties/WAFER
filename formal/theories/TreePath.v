(* SPDX-License-Identifier: Apache-2.0 *)
(* Lift the finite checks to a physical path for an arbitrary execution.
   Once per loop the trial port consumes the one reply being tested.
   The port extension discharges that trial with the actual tree step. *)
From Sable Require Export TreeCut.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module TreePath.
  Import TreeBus TreeControl TreeCut.
  Local Open Scope N_scope.
  Local Opaque BankArray.view TreeWasm.initial QuickClock.tick Rapid.replay
    Burst.replay Protection.allowed.
  Lemma same {A} (dev:port A):RamPort.refines eq dev dev.
  Proof.
    constructor;intros;subst.
    - destruct (read dev s q);[now split|exact I].
    - destruct (write dev s q v);[reflexivity|exact I].
  Qed.
  Lemma row o z:verifies o z=true ->
    Burst.path eq (io o z)
      (Burst.Frame (slots_at o,false) (file_at o) 0)
      (Burst.Frame (slots_at (after o z),true) (file_at (after o z)) (cycles o z)).
  Proof.
    unfold verifies. destruct (Rapid.replay _ _ _) as [r|] eqn:E;[|discriminate].
    pose proof (proj2 (Rapid.many _ _ (source o) _ (shape o) E)) as D.
    destruct r as [[u b] regs n]. cbn [Rapid.bank Rapid.elapsed Rapid.regs].
    rewrite !andb_true_iff,N.eqb_eq. intros [[[-> ->] V] G].
    destruct (slot_dec u (slots_at (after o z)));[|discriminate]. subst u. apply regs_ok in G.
    apply (Burst.many _ _ _ (same (io o z)) (fuel o z)).
    unfold Rapid.view in D. cbn [Rapid.bank Rapid.elapsed Rapid.regs] in D.
    rewrite G in D. exact D.
  Qed.
  Definition moves o s p t n log:=
    Path.moves model (slots_at o,s) Idle (file_at o) n log (slots_at p,t) Idle (file_at p).
  Theorem one o k z s t:at_row o k -> small k z=true ->
    TreeStore.move (instruction k) s=Some (t,z) ->
    exists n log,moves o s (after o z) t n log /\ N.of_nat n=cycles o z.
  Proof.
    intros A B M.
    destruct (row _ _ (covers _ _ _ A B) (slots_at o,false) eq_refl)
      as [w [n [es [E [C D]]]]].
    cbn [Burst.regs Burst.bank Burst.elapsed] in E,C,D. subst w.
    destruct A as [_ [_ <-]]. exists n,es. split;[|exact (eq_sym C)].
    exact (proj2 (PortExtension.lift _ _ _ _ _ _ _ _ _ _ _
      (extension _ _ _ _ M) D (safe _))).
  Qed.
  Definition entry_cost (o:node):=match o with None=>457|Some _=>0 end.
  Definition exit_cost k:=if k=?0 then 216 else 0.
  Definition arrived o k:=In o cuts /\ pc o=k /\ stop o=(k=?0).
  Lemma resume o k:k<>0 -> arrived o k -> at_row o k.
  Proof. intros E [I [D S]]. rewrite (proj2 (N.eqb_neq _ _) E) in S. now split. Qed.
  Lemma entered o k:arrived o k -> entry_cost o=0.
  Proof.
    intros [_ [<- H]]. destruct o as [[x z]|];[reflexivity|discriminate].
  Qed.
  Inductive rows:N->TreeStore.store->N->TreeStore.store->N->Prop:=
    | unit_row k s z t:active k=true -> TreeStore.move (instruction k) s=Some (t,z) ->
        small k z=true -> rows k s (next k z) t 1
    | combine k s j u i t a b:j<>0 ->
        rows k s j u a -> rows j u i t b -> rows k s i t (a + b).
  Lemma count k s i t:span k s i t -> exists a,rows k s i t a.
  Proof.
    intro E. induction E.
    - exists 1. now apply unit_row.
    - destruct IHE1 as [a A],IHE2 as [b B]. exists (a + b). exact (combine _ _ _ _ _ _ _ _ H A B).
  Qed.
  Theorem path k s i t a:rows k s i t a -> forall o,at_row o k ->
    exists p n log,arrived p i /\ moves o s p t n log /\
      N.of_nat n + exit_cost i=entry_cost o + a*704.
  Proof.
    intro W. induction W as [k s z t A M B|k s j u i t a b J X IH Y KH];intros o D.
    - destruct (one _ _ _ _ _ D B M) as [n [es [P L]]].
      exists (after o z),n,es. split;[exact (successor _ _ _ D A B)|].
      split;[exact P|]. rewrite L. unfold cycles,entry_cost,exit_cost.
      rewrite (proj2 (proj2 (successor _ _ _ D A B))).
      destruct (next k z=?0),o;reflexivity.
    - destruct (IH _ D) as [p [n [es [R [F L]]]]].
      destruct (KH _ (resume _ _ J R)) as [q [m [fs [S [G K]]]]].
      exists q,(n+m)%nat,(es++fs). split;[exact S|].
      split;[exact (Path.compose F G)|].
      rewrite (entered _ _ R) in K. unfold exit_cost in L.
      rewrite (proj2 (N.eqb_neq _ _) J) in L. rewrite Nat2N.inj_add. lia.
  Qed.
  Definition clocks a:=242+704*a.
  Definition begin_run (s:TreeStore.store):=(TreeBus.empty,s).
  Definition completed s t a:=
    exists w,Closed.run model (N.to_nat (clocks a)) (begin_run s) Idle PhysicalState.empty=Some w /\
      Closed.status w=0 /\ x0 (fst (Closed.state w))=0 /\
      snd (Closed.state w)=t /\ N.of_nat (Closed.clocks w)=clocks a.
  Theorem run s t a:rows 0 s 0 t a -> completed s t a.
  Proof.
    intro E. destruct (path _ _ _ _ _ E None (conj (or_introl eq_refl) (conj eq_refl eq_refl)))
      as [p [n [es [[_ [_ T]] [P K]]]]].
    destruct (halted p T) as [H [Z V]].
    pose proof (Burst.halt model (file_at p) (slots_at p,t) H
      (proj2 (N.ltb_lt (file_at p Status) 256) (ltac:(rewrite Z;lia)))) as F.
    rewrite Z in F. pose proof (Path.completes _ _ _ _ _ _ _ _ _ _ _ P F) as D.
    change (file_at None) with (BankArray.view BankArray.blank) in D.
    rewrite BankArray.zero in D. cbn [entry_cost exit_cost] in K.
    change (N.of_nat n+216=457+a*704) in K.
    assert (L:clocks a=N.of_nat (n+1)) by (unfold clocks;lia).
    unfold completed. rewrite L,Nat2N.id.
    eexists. split;[exact D|]. exact (conj eq_refl (conj V (conj eq_refl eq_refl))).
  Qed.
  Theorem total s t:span 0 s 0 t -> exists a,rows 0 s 0 t a /\ completed s t a.
  Proof.
    intro E. destruct (count _ _ _ _ E) as [a R]. exists a. exact (conj R (run _ _ _ R)).
  Qed.
End TreePath.
