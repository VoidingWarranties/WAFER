(* SPDX-License-Identifier: Apache-2.0 *)
(* Replay a control path on any implementation of the storage
   interface, including one with a finite allocation budget. *)
From WAFER Require Export TreeReset.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module TreeRoute.
  Import TreeBus TreeControl TreeCut TreePath.
  Local Open Scope N_scope.
  Local Opaque TreeWasm.initial BankArray.view Closed.run.
  Section Machine.
  Context {Storage:Type} (operation:TreeBus.service Storage).
  Definition memory:=TreeBus.device operation.
  Definition model:=TreePermit.limited true memory.
  Definition carry (s t:Storage) (p:slots*bool):=
    (fst p,if snd p then t else s).
  Theorem extension op s t z:operation op s=Some (t,z) ->
    PortExtension.extends (trial op z) model (carry s t).
  Proof.
    intro M. constructor.
    - intros [m b] q w v. unfold model,memory,trial,device,carry,TreePermit.limited. cbn [read fst snd].
      unfold probe. cbn [fst snd]. destruct (TreePermit.allowed _ _ _);[|discriminate].
      destruct (fetch_word _ _);[|discriminate]. intro E. injection E as <- <-. reflexivity.
    - intros [m b] q v w. unfold model,memory,trial,device,carry,TreePermit.limited. cbn [write fst snd].
      unfold commit. destruct (TreePermit.allowed _ _ _);[|discriminate].
      destruct (region q=?10).
      + destruct (_ && _);[|discriminate]. destruct (reply m);[discriminate|].
        unfold once. destruct b;[discriminate|]. cbn [negb andb].
        destruct (N.eqb_spec (x2 m) op);[|discriminate]. intro E.
        injection E as <-. subst op. rewrite M. reflexivity.
      + destruct (put m q v);[|discriminate]. intro E. injection E as <-. reflexivity.
  Qed.
  Definition moves o s p t n log:=
    Path.moves model (slots_at o,s) Idle (file_at o) n log (slots_at p,t) Idle (file_at p).
  Theorem one o k z s t:at_row o k -> small k z=true ->
    operation (instruction k) s=Some (t,z) ->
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
  Inductive rows:N->Storage->N->Storage->N->Prop:=
    | unit_row k s z t:active k=true -> operation (instruction k) s=Some (t,z) ->
        small k z=true -> rows k s (next k z) t 1
    | combine k s j u i t a b:j<>0 ->
        rows k s j u a -> rows j u i t b -> rows k s i t (a + b).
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
  Definition begin_run (s:Storage):=(TreeBus.empty,s).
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
  Theorem raw s t a:rows 0 s 0 t a ->
    exists w, Closed.run memory (N.to_nat (clocks a)) (begin_run s) Idle PhysicalState.empty=Some w /\
      Closed.status w=0 /\ x0 (fst (Closed.state w))=0 /\
      snd (Closed.state w)=t /\ N.of_nat (Closed.clocks w)=clocks a.
  Proof.
    intro E. destruct (path _ _ _ _ _ E None (conj (or_introl eq_refl) (conj eq_refl eq_refl)))
      as [p [n [es [[_ [_ T]] [P K]]]]].
    pose proof (proj2 (PortExtension.lift model memory id _ _ _ _ _ _ _ _
      (TreeReset.extends memory true) P (safe p))) as U.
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
  End Machine.
End TreeRoute.
