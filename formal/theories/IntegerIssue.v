(* SPDX-License-Identifier: Apache-2.0 *)
(* Factor the issue clock into simultaneous writes and a mode decision.
   Each conditional expression below is reduced from the actual rule. *)
From Sable Require Export NumWords.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords.
Module IntegerIssue.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition starting s := issue s /\ floating (s Op)=false.
  Definition route_patch : patch.
  Proof.
    let e := eval unfold U.issue_integer in U.issue_integer in
    lazymatch e with Logic.seqp ?xs =>
      let a := eval cbn [List.last] in (List.last xs skip) in exact a end.
  Defined.
  Definition seed (s:file) r :=
    match r with
    | A=>compute I.lhs s pins | B=>compute I.rhs s pins | C=>compute I.direct s pins
    | Sign=>compute I.negate_result s pins
    | Subtract=>compute (bor I.comparing (Logic.is I.fn 4)) s pins
    | Count=>if wide (s Op) then 64 else 32
    | Fault|Sticky|Hits=>0
    | NState=>number Finish
    | _=>s r end.
  Lemma setup s r :
    starting s -> observation r=false -> r<>State -> r<>Done ->
    step s r=Mirror.run route_patch s pins r (seed s r).
  Proof.
    intros [A F] R S D.
    rewrite (micro _ _ States.Idle (or_introl A) (proj1 (proj2 (proj1 A))) R S).
    change (Mirror.run (Cycle.operation (number States.Idle)) s pins r (Cycle.clear_done r (s r)))
      with (Mirror.run U.issue s pins r (Cycle.clear_done r (s r))).
    unfold U.issue,Logic.when_. rewrite Cycle.if_run,BusStep.phase,(proj2 A),N.eqb_refl.
    cbn [Logic.seqp fold_right]. rewrite !Cycle.both_run,Cycle.if_run.
    change (truth (compute Logic.floating s pins)) with (floating (s Op)).
    rewrite F. unfold U.issue_integer. cbn [Logic.seqp fold_right].
    rewrite !Cycle.both_run. destruct r;try contradiction;try discriminate;reflexivity.
  Qed.
  Inductive route := Direct | Sum | CountOnes | Multiply | Division | Shifting.
  Definition decode op :=
    if negb (op <? 167) then Direct else
    if comparing op then if fn op =? 0 then Direct else Sum else
    if negb (2 <? fn op) then CountOnes else
    if negb (4 <? fn op) then Sum else
    if fn op =? 5 then Multiply else
    if negb (9 <? fn op) then Division else
    if negb (12 <? fn op) then Direct else Shifting.
  Definition amount := cat (lit 1 0) (cat (band I.wide (Logic.atbit 5 Logic.y))
    (Logic.bits_lo 5 Logic.y)).
  Definition action m :=
    match m with
    | Direct=>Logic.ngoto Finish
    | Sum=>Logic.ngoto States.Add
    | CountOnes=>Logic.ngoto CountBits
    | Multiply=>both (Logic.putn C 0) (Logic.ngoto Product)
    | Division=>U.prepare_div
    | Shifting=>both (put Count amount) (Logic.ngoto Shift)
    end.

  Lemma dispatch s r d :
    Mirror.run route_patch s pins r d=Mirror.run (action (decode (s Op))) s pins r d.
  Proof.
    unfold route_patch. rewrite !Cycle.if_run.
    change (truth (compute (Logic.ge Logic.op 167) s pins)) with (truth (flag (negb (s Op <? 167)))).
    change (truth (compute (Logic.le I.fn 2) s pins)) with (truth (flag (negb (2 <? fn (s Op))))).
    change (truth (compute (Logic.le I.fn 4) s pins)) with (truth (flag (negb (4 <? fn (s Op))))).
    change (truth (compute (Logic.le I.fn 9) s pins)) with (truth (flag (negb (9 <? fn (s Op))))).
    change (truth (compute (Logic.le I.fn 12) s pins)) with (truth (flag (negb (12 <? fn (s Op))))).
    change (truth (compute (Logic.is I.fn 0) s pins)) with (truth (flag (fn (s Op) =? 0))).
    change (truth (compute (Logic.is I.fn 5) s pins)) with (truth (flag (fn (s Op) =? 5))).
    change (truth (compute I.comparing s pins)) with (comparing (s Op)).
    rewrite !truth_flag. unfold decode.
    repeat match goal with
    | |- context [action (if ?b then _ else _)] => destruct b
    end;reflexivity.
  Qed.
  Lemma clock s k r : starting s -> decode (s Op)=k -> observation r=false -> r<>State -> r<>Done ->
    step s r=Mirror.run (action k) s pins r (seed s r).
  Proof. intros U0 E R S D. now rewrite (setup s r U0 R S D),dispatch,E. Qed.
  Lemma subtract s :
    seed s Subtract=flag (comparing (s Op) || (fn (s Op) =? 4)).
  Proof.
    change (N.lor (compute I.comparing s pins) (flag (fn (s Op) =? 4))=
      flag (comparing (s Op) || (fn (s Op) =? 4))).
    now rewrite cmp,Addresses.or_flag.
  Qed.
  Lemma direct s : starting s -> decode (s Op)=Direct ->
    running (step s) Finish /\ step s Fault=0 /\ step s C=compute I.direct s pins.
  Proof.
    intros [O F] E. split;[apply arriving;[exact O|]|split];
      rewrite (clock _ _ _ (conj O F) E);try discriminate;reflexivity.
  Qed.
  Lemma compute_direct s v : starting s -> decode (s Op)=Direct ->
    result (s Op) (compute I.direct s pins)=v ->
    calculated s 2 v 0.
  Proof.
    intros A R V. destruct (direct _ A R) as [N [L H]].
    assert (C:clocked s) by (left;exact (proj1 A)).
    refine (NumericPath.extend _ 1 _ 1 _ _ (tick C) _).
    apply finish;[exact N|now rewrite H,(frozen _ Op C eq_refl)|exact L].
  Qed.

  Definition direct_value op x y :=
    if negb (op <? 167) then
        if op =? 172 then (if truth (field 31 1 x) then white 32 else 0)*2^32+x mod 2^32 else x
    else if comparing op then flag (select (wide op) x =? 0)
    else if fn op =? 10 then N.land x y
    else if fn op =? 11 then N.lor x y else N.lxor x y.
  Lemma direct_formula s :
    compute I.direct s pins=direct_value (s Op) (s Data) (s Y).
  Proof.
    unfold I.direct,Logic.cases. cbn [fold_right fst snd].
    rewrite !Addresses.mux_run.
    change (truth (compute (Logic.ge Logic.op 167) s pins)) with (truth (flag (negb (s Op <? 167)))).
    change (truth (compute (Logic.opcode 172) s pins)) with (truth (flag (s Op =? 172))).
    change (truth (compute I.comparing s pins)) with (comparing (s Op)).
    rewrite !Addresses.is_flag,!function,!truth_flag.
    change (clip 5 10) with 10. change (clip 5 11) with 11.
    change (compute (Logic.pad 63 (Logic.is I.lhs 0)) s pins) with
      (flag (compute I.lhs s pins =? 0)). rewrite lhs.
    change (compute (cat (Logic.fill 32 (Logic.atbit 31 Logic.x)) (Logic.bits_lo 32 Logic.x)) s pins)
      with ((if truth (field 31 1 (s Data)) then white 32 else 0)*2^32+field 0 32 (s Data)).
    now rewrite low.
  Qed.
  Theorem direct_contract op x y :
    floating op=false -> decode op=Direct ->
    contract op x y 2 (result op (direct_value op x y)) 0.
  Proof.
    intros F K s O X A B. apply compute_direct;[split;[exact O|now rewrite X]|now rewrite X|].
    now rewrite direct_formula,X,A,B.
  Qed.
  Lemma sum s : starting s -> decode (s Op)=Sum ->
    running (step s) States.Add /\ step s Fault=0 /\
    step s A=select (wide (s Op)) (s Data) /\ step s B=select (wide (s Op)) (s Y) /\
    step s Subtract=flag (comparing (s Op) || (fn (s Op) =? 4)).
  Proof.
    intros O E. rewrite <-lhs,<-rhs,<-subtract.
    split;[apply arriving;[exact (proj1 O)|]|repeat split];
      rewrite (clock _ _ _ O E);try discriminate;reflexivity.
  Qed.
End IntegerIssue.
