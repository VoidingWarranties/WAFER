(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export LongDivision Stages IntegerAdd.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords.
Module DivideClock.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module L:=LongDivision.
  Lemma high w c : sign w c=flag (L.high w c).
  Proof.
    replace (sign w c) with ((c/WasmWord.half w) mod 2) by (destruct w;reflexivity).
    unfold L.high. rewrite WasmWord.twice,(N.mul_comm 2 (WasmWord.half w)),N.Div0.mod_mul_r.
    pose proof (WasmWord.pos w) as P. rewrite WasmWord.twice in P.
    pose proof (N.mod_lt c (WasmWord.half w) ltac:(lia)).
    pose proof (N.mod_lt (c/WasmWord.half w) 2 ltac:(lia)).
    remember ((c/WasmWord.half w) mod 2) as b.
    destruct (N.leb_spec (WasmWord.half w) (c mod WasmWord.half w+
      WasmWord.half w * b));unfold flag;destruct b as [|[z|z|]];try reflexivity;try lia.
    rewrite N.mul_1_r in H1. exact (False_rect _ (N.lt_irrefl _ (N.le_lt_trans _ _ _ (N.le_add_l _ _) H1))).
  Qed.
  Lemma partial s w :
    running s Divide -> wide (s Op)=w -> s A<2^63 ->
    compute U.partial s pins=L.part w (s A) (s C).
  Proof.
    intros H <- P. rewrite (Carry.at_mode _ _ H).
    change (field 0 63 (s A)*2+sign (wide (s Op)) (s C)=L.part (wide (s Op)) (s A) (s C)).
    rewrite low,high. unfold clip. now rewrite (N.mod_small (s A)).
  Qed.
  Lemma total s w :
    running s Divide -> wide (s Op)=w -> s A<2^63 ->
    compute U.total s pins=Carry.wide (L.part w (s A) (s C)) (s B) true.
  Proof.
    intros H E P. rewrite <- (partial _ _ H E P), (Carry.total _ (proj1 H)),(Carry.at_mode _ _ H).
    reflexivity.
  Qed.
  Lemma no_borrow s w :
    running s Divide -> wide (s Op)=w -> s A<2^63 ->
    compute U.carry s pins=flag (L.ge w (s B) (s A) (s C)).
  Proof.
    intros H E P. rewrite (Carry.bit _ (proj1 H)), (total _ _ H E P).
    f_equal. apply Carry.borrow. exact (Machine.bound _ (proj1 H) B).
  Qed.

  Lemma remainder s w :
    running s Divide -> wide (s Op)=w -> s A<2^63 ->
    compute U.remainder s pins=L.rem w (s B) (s A) (s C).
  Proof.
    intros H E P. pose proof (NumWords.bound _ U.partial _ (proj1 H)) as X.
    rewrite (partial _ _ H E P) in X.
    unfold U.remainder. rewrite Addresses.mux_run,Carry.sum,
      (no_borrow _ _ H E P),(total _ _ H E P),truth_flag.
    change (L.part w (s A) (s C)<2^64) in X.
    unfold L.rem,L.ge,Carry.wide. destruct (N.leb_spec (s B) (L.part w (s A) (s C))).
    - symmetry. apply N.mod_unique with 1;lia.
    - rewrite N.sub_0_r. exact (partial _ _ H E P).
  Qed.
  Lemma mask w z : (z mod 2^64) mod WasmWord.modulus w=z mod WasmWord.modulus w.
  Proof.
    rewrite <-(WasmWord.truncate w _ (N.mod_lt z (2^64) ltac:(discriminate))).
    apply IntegerAdd.truncate64.
  Qed.
  Lemma digit s w :
    running s Divide -> wide (s Op)=w -> s A<2^63 ->
    compute U.digit s pins mod WasmWord.modulus w =
      L.digit w (s B) (s A) (s C) mod WasmWord.modulus w.
  Proof.
    intros H E P.
    change ((field 0 63 (s C)*2+compute U.carry s pins) mod WasmWord.modulus w=
      L.digit w (s B) (s A) (s C) mod WasmWord.modulus w).
    rewrite Stages.shift,(no_borrow _ _ H E P).
    change (modulus 64) with (2^64).
    rewrite <- N.Div0.add_mod_idemp_l,mask,N.Div0.add_mod_idemp_l. reflexivity.
  Qed.
  Definition take_rem op := negb (fn op <? 8).
  Lemma update s : running s Divide -> forall r,
    observation r=false -> r<>State -> r<>Done ->
    step s r=if s Count =? 1 then
      execute (both (put A (mux (Logic.ge I.fn 8) U.remainder U.digit))
        (Logic.ngoto ApplySign)) s pins r
      else execute (Logic.seqp [put C U.digit;put A U.remainder;U.tick]) s pins r.
  Proof.
    intros H r E R D. rewrite (Stages.once _ _ _ H E R D).
    change (execute (Cycle.operation (number Divide)) s pins r) with (execute U.divide s pins r).
    unfold U.divide,execute. rewrite Cycle.if_run.
    change (truth (compute (Logic.is U.n 1) s pins)) with (truth (flag (s Count =? 1))).
    now rewrite truth_flag.
  Qed.

  Lemma more s : running s Divide -> 1 < s Count ->
    running (step s) Divide /\ step s Count=s Count-1 /\
    step s A=compute U.remainder s pins /\ step s C=compute U.digit s pins.
  Proof.
    intros R K. assert (N:s Count =? 1=false) by (apply N.eqb_neq;lia).
    split;[apply (proceed _ _ _ R ltac:(discriminate))|repeat split];
      rewrite (update _ R),N by (try discriminate;reflexivity);
      try reflexivity;[exact (proj2 (proj2 (proj2 R)))|exact (Stages.tick _ (proj1 R) ltac:(lia))].
  Qed.
  Lemma last s : running s Divide -> s Count=1 ->
    running (step s) ApplySign /\
    step s A=if take_rem (s Op) then compute U.remainder s pins else compute U.digit s pins.
  Proof.
    intros R K. split;[apply (proceed _ _ _ R ltac:(discriminate))|];
      rewrite (update _ R),K by (try discriminate;reflexivity);[reflexivity|].
    change (compute (mux (Logic.ge I.fn 8) U.remainder U.digit) s pins=if take_rem (s Op) then compute U.remainder s pins else compute U.digit s pins).
    rewrite Addresses.mux_run. change (compute (Logic.ge I.fn 8) s pins) with
      (flag (take_rem (s Op))). now rewrite truth_flag.
  Qed.
  Definition answer op x d := if take_rem op then x mod d else x/d.
  Lemma loop n s w x :
    running s Divide -> wide (s Op)=w -> x<WasmWord.modulus w ->
    0 < s Count -> s Count=N.of_nat n ->
    L.inv w x (s B) (2^s Count) (s A) (s C) ->
    exists t, moves s n t /\ running t ApplySign /\ t Sign=s Sign /\ t Fault=s Fault /\
      t A mod WasmWord.modulus w=answer (s Op) x (s B).
  Proof.
    revert s. induction n as [|n IH];intros s R E X P K J.
    - change (s Count=0) in K. lia.
    - rewrite Nat2N.inj_succ in K. rewrite K,N.pow_succ_r in J by lia.
      pose proof (L.small _ _ _ _ _ _ X J) as M.
      pose proof (L.next _ _ _ _ _ _ _ J (digit _ _ R E M)) as Y0.
      rewrite <-(remainder _ _ R E M) in Y0.
      assert (S:step s Sign=s Sign) by (apply (unchanged _ _ _ R);try discriminate;reflexivity).
      assert (F:step s Fault=s Fault) by (apply (unchanged _ _ _ R);try discriminate;reflexivity).
      pose proof (fire _ _ R) as U0. pose proof (frozen _ Op U0 eq_refl) as O0.
      destruct (N.eq_dec (s Count) 1) as [H|H].
      + assert (n=O) by lia. subst n. destruct (last _ R H) as [G Z].
        destruct (L.complete _ _ _ _ _ Y0) as [V W].
        exists (step s). split;[exact (tick U0)|]. split;[exact G|].
        split;[exact S|]. split;[exact F|].
        rewrite Z. unfold answer. destruct (take_rem (s Op));[|exact W].
        rewrite V. apply N.mod_small. pose proof (N.Div0.mod_le x (s B)). lia.
      + destruct (more _ R ltac:(lia)) as [G [D [V W]]].
        assert (B0:step s B=s B) by (apply (unchanged _ _ _ R);try discriminate;reflexivity).
        assert (N:step s Count=N.of_nat n) by lia.
        destruct (IH _ G ltac:(now rewrite O0) X ltac:(lia) N
          ltac:(rewrite N,B0,V,W;exact Y0)) as [t [Q [A0 [S0 [F0 T]]]]].
        exists t. split;[exact (then_ (tick U0) Q)|]. split;[exact A0|].
        rewrite S0,F0,T,S,F,O0,B0. auto.
  Qed.
End DivideClock.
