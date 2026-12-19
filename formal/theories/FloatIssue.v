(* SPDX-License-Identifier: Apache-2.0 *)
(* Separate opcode-only steering from the early results that depend
   on the operand classes and bit patterns. *)
From Sable Require Export FloatWord.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords.
Module FloatIssue.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module F:=Logic.FloatUnit.
  Module W:=FloatWord.
  Definition test op (c:Mirror.bit):=truth (compute c (lookup op) pins).
  Definition src op:=test op F.src64.
  Definition dst op:=test op F.dst64.
  Definition integer op:=test op F.word64.
  Definition unsigned op:=test op F.unsigned.
  Definition fn op:=compute F.fn (lookup op) pins.
  Definition to_int op:=test op F.to_integer.
  Definition from_int op:=test op F.from_integer.
  Definition resize op:=test op F.resize.
  Definition table : list (Mirror.bit*F.choice)*F.choice.
  Proof.
    let x:=eval unfold F.decision in F.decision in
      lazymatch x with F.first ?xs ?d =>exact (xs,d) end.
  Defined.
  Definition value (s:file) (c:F.choice):=
    (truth (compute (fst c) s pins),compute (snd c) s pins).
  Definition pick s (xs:list (Mirror.bit*F.choice)) d :=
    List.fold_right (fun row b=>if truth (compute (fst row) s pins) then snd row else b) d xs.
  Lemma priority s xs d : value s (F.first xs d)=value s (pick s xs d).
  Proof.
    induction xs as [|[c v] xs IH];[reflexivity|].
    change (value s (F.select c v (F.first xs d))=
      value s (if truth (compute c s pins) then v else pick s xs d)).
    unfold value at 1. cbn [F.select fst snd]. rewrite !Addresses.mux_run.
    destruct (truth (compute c s pins));[reflexivity|exact IH].
  Qed.
  Lemma same s xs d :
    Forall (fun row:Mirror.bit*F.choice=>
      truth (compute (fst row) s pins)=test (s Op) (fst row)) xs ->
    pick s xs d=pick (lookup (s Op)) xs d.
  Proof.
    intro A. induction A;[reflexivity|]. unfold pick in *;cbn [List.fold_right].
    exact (f_equal2 (fun b (v:F.choice)=>if b:bool then snd x else v) H IHA).
  Qed.
  Definition choice op:=pick (lookup op) (fst table) (snd table).
  Lemma decision s :
    (truth (compute F.fast s pins),compute F.direct s pins)=value s (choice (s Op)).
  Proof.
    change (value s (F.first (fst table) (snd table))=value s (choice (s Op))).
    unfold choice. rewrite priority. refine (f_equal (value s) (same _ _ _ _)). repeat constructor.
  Qed.
  Definition starting s := issue s /\ floating (s Op)=true.
  Definition route_patch : patch.
  Proof.
    let e:=eval unfold U.issue_float in U.issue_float in
    lazymatch e with Logic.seqp ?xs =>
      let a:=eval cbn [List.last] in (List.last xs skip) in exact a end.
  Defined.
  Definition seed (s:file) r :=
    match r with
    | A=>compute F.mant_x s pins | B=>compute F.mant_y s pins | C=>compute F.direct s pins
    | EA=>compute F.exp_x s pins | EB=>compute F.exp_y s pins
    | Sign=>compute F.negative s pins | Subtract=>compute F.sub s pins
    | Fault|Sticky=>0 | NState=>number Finish | _=>s r end.
  Lemma setup s r :
    starting s -> observation r=false -> r<>State -> r<>Done ->
    step s r=Mirror.run route_patch s pins r (seed s r).
  Proof.
    intros [A0 F0] R S D.
    rewrite (micro _ _ States.Idle (or_introl A0) (proj1 (proj2 (proj1 A0))) R S).
    change (Mirror.run (Cycle.operation (number States.Idle)) s pins r (Cycle.clear_done r (s r)))
      with (Mirror.run U.issue s pins r (Cycle.clear_done r (s r))).
    unfold U.issue,Logic.when_. rewrite Cycle.if_run,BusStep.phase,(proj2 A0),N.eqb_refl.
    cbn [Logic.seqp fold_right]. rewrite !Cycle.both_run,Cycle.if_run.
    change (truth (compute Logic.floating s pins)) with (floating (s Op)).
    rewrite F0. unfold U.issue_float. cbn [Logic.seqp fold_right].
    rewrite !Cycle.both_run. destruct r;try contradiction;try discriminate;reflexivity.
  Qed.
End FloatIssue.
