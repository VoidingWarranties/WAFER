(* SPDX-License-Identifier: Apache-2.0 *)
(* Halfword transfers exist for linear memory. The firewall disallows
   them in the code region. Check that no scheduled rule can put such
   a read header on the bus, even following a stall or a reset. *)
From Sable Require Export BusStep Peripheral.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module HeadShape.
  Local Open Scope N_scope.
  Definition keeps a:=forall s p v,v<>17 -> run a s p Header v<>17.
  Lemma seq a b:keeps a -> keeps b -> keeps (both a b).
  Proof. intros A B s p v H. apply B,A,H. Qed.
  Lemma mux c a b:keeps a -> keeps b -> keeps (either c a b).
  Proof.
    intros A B s p v H. rewrite Cycle.if_run.
    destruct (truth _);[apply A|apply B];exact H.
  Qed.
  Lemma mem w a n v j:keeps (Logic.Bus.launch w Mem a n v j).
  Proof.
    unfold Logic.Bus.launch,Logic.seqp. cbn [List.fold_right]. apply seq.
    - intros s p d H. change (compute w s p*128+(compute n s p*16+4)<>17). lia.
    - repeat first [apply seq|apply mux|exact (fun _ _ _ H=>H)].
  Qed.
  Lemma float:keeps Logic.DecodeUnit.read_float.
  Proof.
    intros s p d H. change ((if truth (compute (Logic.is Logic.Bus.byte 67) s p)
      then 3 else 7)*16+1<>17).
    destruct (truth _);discriminate.
  Qed.
  Ltac check :=
    lazymatch goal with
    | |- keeps Logic.DecodeUnit.read_float => exact float
    | |- keeps (Logic.Bus.launch _ Mem _ _ _ _) => apply mem
    | |- keeps (both _ _) => apply seq; check
    | |- keeps (either _ _ _) => apply mux; check
    | |- keeps (put Header _) => intros;discriminate
    | |- keeps (put _ _) => exact (fun _ _ _ H=>H)
    | |- keeps skip => exact (fun _ _ _ H=>H)
    | |- keeps Mirror.reset => intros;discriminate
    | |- keeps (@List.fold_right _ _ _ _ _) =>
        progress cbn [List.fold_right List.map List.app List.concat fst snd];check
    | |- keeps ?a =>
        let rec head a:=lazymatch a with
          | ?f ?x=>head f
          | ?f=>unfold f at 1;check
          end in head a
    end.
  Theorem update:keeps Logic.update.
  Proof.
    unfold Logic.update. apply mux;[apply seq|intros;discriminate].
    - unfold Logic.Engine.cycle,Logic.Engine.transitions,Logic.Calls.transitions,
        Logic.Labels.transitions,Logic.DecodeUnit.transitions,Logic.MemoryUnit.transitions.
      check.
    - check.
  Qed.
  Definition safe (s:file):=s Header<>17.
  Theorem cycle s p:safe s -> safe (tick s p).
  Proof.
    unfold safe,tick. rewrite read_clear,Clock.select. apply update.
  Qed.
  Theorem reset:safe empty.
  Proof. discriminate. Qed.
  Lemma header s f oe:safe s -> observe s=(17,f,oe) -> f<>12.
  Proof.
    intros H E ->. destruct (N.eq_dec (s State) (number Head)) as [J|J].
    - rewrite (BusStep.head_pins _ J) in E. injection E. congruence.
    - destruct (N.eq_dec (s State) (number Halt)) as [T|T].
      + rewrite (BusStep.status _ T) in E. destruct (s Status=?0);discriminate.
      + destruct (Cycle.bus (s State)) eqn:D;
          [|rewrite (BusStep.idle _ D T) in E;discriminate].
        unfold Cycle.bus in D. rewrite !orb_true_iff,!N.eqb_eq in D.
        destruct D as [[V|V]|V].
        * contradiction (J V).
        * rewrite (BusStep.address_pins _ V) in E. discriminate.
        * rewrite (BusStep.data_pins _ V) in E. destruct (PhysicalState.bit _ _);discriminate.
  Qed.
  Definition check_header b:=(b<?256) && legal (field 4 3 b) && (clip 4 b<=?10) && negb (b=?17).
  Definition shape wr r n:=(r<=?10) && ((n=?1)||(n=?2)||(n=?4)||(n=?8)) &&
    (wr || negb ((r=?1) && (n=?2))).
  Definition valid wr q:=shape wr (region q) (N.of_nat (size q))=true.
  Definition cleared l:=match l with
    | Idle|Sending _=>True
    | Peripheral.Addr h _ _=>check_header h=true
    | First q=>valid false q
    | Receiving q _=>valid true q end.
  Lemma header_table:forallb (fun i=>let h:=N.of_nat i in
    negb (check_header h) || shape (PhysicalState.bit 7 h) (clip 4 h) (N.of_nat (bytes h)))
    (List.seq 0 256)=true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma parse_ok h b bs:check_header h=true ->
    valid (PhysicalState.bit 7 h) (parse h b bs).
  Proof.
    intro H. pose proof H as J. unfold check_header in J.
    rewrite !andb_true_iff,N.ltb_lt in J.
    assert (L:In (N.to_nat h) (List.seq 0 256)) by (apply in_seq;lia).
    pose proof (proj1 (forallb_forall _ _) header_table _ L) as K. cbv beta zeta in K.
    rewrite N2Nat.id,H in K. exact K.
  Qed.
  Lemma draining xs:cleared (drain xs).
  Proof. now destruct xs. Qed.
  Theorem step {M} (io:port M) m l s a c r u es:
    safe s -> cleared l ->
    respond io m l (observe s)=Some (Drive a c r u es) -> cleared r.
  Proof.
    intros H L. destruct (observe s) as [[b f] oe] eqn:V.
    unfold respond. destruct ((oe=?252) && (b<?256)) eqn:P;[|discriminate].
    apply andb_true_iff in P as [_ B].
    destruct l as [|h k bs|q|[|x xs]|q bs];cbv zeta;try discriminate.
    - destruct (f=?0);[destruct (b=?0);[intro G;injection G as _ _ <- _ _;exact I|discriminate]|].
      destruct (f=?32),(f=?96);try (destruct (b=?0);discriminate).
      match goal with |- (if ?g then _ else _)=_ -> _=>destruct g eqn:F end;[|discriminate].
      intro G. injection G as _ _ <- _ _. cbn [cleared]. unfold check_header.
      rewrite !andb_true_iff in F. destruct F as [[A D] R].
      rewrite B,D,R. cbn [andb]. apply negb_true_iff,N.eqb_neq.
      intros ->. apply orb_true_iff in A. destruct A as [A|A];[|apply andb_true_iff in A as [_ X];discriminate].
      exact (header _ _ _ H V (proj1 (N.eqb_eq _ _) A)).
    - destruct (f=?4);[|discriminate].
      destruct (Nat.eqb _ _);intro G;injection G as _ _ <- _ _;[|exact L].
      pose proof (parse_ok _ k (bs++[b]) L) as J.
      destruct (PhysicalState.bit _ _);exact J.
    - destruct (_ && _);[|discriminate]. unfold begin_read.
      destruct (read io _ _) as [[v t]|].
      + destruct (Wire.le _ _) as [|y ys];[discriminate|].
        intro G. injection G as _ _ <- _ _. apply draining.
      + intro G. injection G as _ _ <- _ _. exact I.
    - destruct (_ && _);[|discriminate]. intro G. injection G as _ _ <- _ _. apply draining.
    - destruct (f=?4);[|discriminate]. unfold put_byte. cbv zeta.
      destruct (Nat.eqb _ _);[destruct (write io _ _ _)|];
        intro G;injection G as _ _ <- _ _;first [exact I|exact L].
  Qed.
End HeadShape.
