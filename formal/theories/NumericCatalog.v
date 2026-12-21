(* SPDX-License-Identifier: Apache-2.0 *)
(* A total byte decoder, typed outcomes and progress for every numeric
   instruction, including unsuccessful division and float conversion. *)
From WAFER Require Export ArithmeticTable.
From Coq Require Import List NArith Bool Lia.
Import ListNotations ArithmeticRow ArithmeticTable NumericInstruction.
Module NumericCatalog.
  Local Open Scope N_scope.
  Definition search x := find (fun e=>x =? fst e) entries.
  Definition lookup x := option_map snd (search x).
  Lemma present x d : lookup x=Some d -> In (x,d) entries.
  Proof.
    unfold lookup,search. destruct (find _ _) as [[y e]|] eqn:E;try discriminate.
    intro H. inversion H;subst. apply find_some in E. destruct E as [E I].
    apply N.eqb_eq in I. now subst.
  Qed.
  Theorem range x : (exists d,lookup x=Some d) <-> 69<=x<=191.
  Proof.
    assert (K: In x (map fst entries) <-> 69<=x<=191).
    { rewrite codes,in_map_iff. split.
      - intros [n [<- C]]. apply in_seq in C. lia.
      - intro L. exists (N.to_nat x). split;[apply N2Nat.id|apply in_seq;lia]. }
    split.
    - intros [d D]. apply K. apply in_map_iff. exists (x,d). split;[reflexivity|now apply present].
    - intro L. apply K in L. apply in_map_iff in L.
      destruct L as [e [H I]]. unfold lookup,search.
      destruct (find _ _) as [a|] eqn:F;[exists (snd a);reflexivity|].
      apply (find_none _ _ F) in I. rewrite H,N.eqb_refl in I. discriminate.
  Qed.
  Theorem decode x : x<256 ->
    (Choice.classify x=Choice.Arithmetic <-> exists d,lookup x=Some d).
  Proof.
    intro L. rewrite range.
    assert (E:forallb (fun x=>
       Bool.eqb (match Choice.classify x with Choice.Arithmetic=>true|_=>false end)
        (Choice.inside x 69 191)) Choice.all=true) by (vm_compute;reflexivity).
    rewrite forallb_forall in E. specialize (E x (Choice.covered x L)).
    rewrite Bool.eqb_true_iff in E. unfold Choice.inside in E.
    assert (K:Choice.classify x=Choice.Arithmetic <->
      match Choice.classify x with Choice.Arithmetic=>true|_=>false end=true)
      by (destruct (Choice.classify x);split;congruence).
    rewrite K,E,andb_true_iff,!negb_true_iff,!N.ltb_ge. tauto.
  Qed.

  Definition bound d := (if unary d then 193 else 257)%nat.
  Theorem sound x d : lookup x=Some d -> covers x d /\ (limit d<=bound d)%nat.
  Proof.
    intro D. apply present in D. split.
    - pose proof all_rows as H. rewrite Forall_forall in H. exact (H _ D).
    - assert (E:forallb (fun e=> Nat.leb (limit (snd e)) (bound (snd e))) entries=true)
        by (vm_compute;reflexivity).
      rewrite forallb_forall in E. now apply Nat.leb_le,(E _ D).
  Qed.
  Theorem retire x d a rom mut snap s i b base vs :
    lookup x=Some d -> accepts d a=true ->
    Retire.at_pc rom snap s i base (inputs a vs) ->
    Reader.byte i=Some (x,b) ->
    exists o n, correct (target d) o /\
      reduce_simple (code a (inst d)) (out o) /\
      (0<n /\ n<=setup a+limit d+14<=314)%nat /\
      post rom mut snap s base vs n b o.
  Proof.
    intros D T P E. destruct (sound _ _ D) as [C L].
    destruct (C a T) as [k [o [R [J O]]]].
    destruct (R rom mut snap s i b base vs P E) as [W [n [H Q]]].
    exists o,n. split;[assumption|]. split;[assumption|]. split;[|assumption].
    unfold bound in L. unfold setup in *. destruct (arity a),(unary d);lia.
  Qed.
End NumericCatalog.
