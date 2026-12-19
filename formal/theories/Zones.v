(* SPDX-License-Identifier: Apache-2.0 *)
(* A byte-indexed grammar. Each body's endpoint names its delimiter,
   while a structured instruction resumes immediately after the end. *)
From Sable Require Export Primitive OpenLabel BranchTable.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire World.
Module Zones.
  Local Open Scope N_scope.
  Module R:=Reader.
  Module B:=BlockStart.
  Definition valid p := CodePort.valid (rom p).
  Definition marker a x d := R.byte a=Some (x,d).
  Definition end_at a := exists d,marker a 11 d.
  Definition flipped z alt (other:list basic_instruction) last :=
    (z=alt /\ alt=last /\ other=[]) \/ marker z 5 alt.
  Definition table a js d e := exists b c,
    marker a 14 b /\ R.u32 b=Some (N.of_nat (length js),c) /\
    BranchTable.targets (js++[d]) c=Some (map N.of_nat (js++[d]),e).
  Definition indirect a j d := exists b c,
    marker a 17 b /\ R.u32 b=Some (N.of_nat j,c) /\ marker c 0 d.
  Inductive flat : R.cursor -> basic_instruction -> R.cursor -> Prop :=
    | basic a op b : Primitive.parse a=Some (op,b) -> flat a op b
    | jump a j b : Access.immediate a 12 j b -> flat a (BI_br j) b
    | conditional a j b : Access.immediate a 13 j b -> flat a (BI_br_if j) b
    | switch a js d b : table a js d b -> flat a (BI_br_table js d) b
    | ret a b : marker a 15 b -> flat a BI_return b
    | direct a j b : Access.immediate a 16 j b -> flat a (BI_call j) b
    | lookup a j b : indirect a j b -> flat a (BI_call_indirect j) b.
  Definition header p a op ty c dest alt :=
    (exists b, marker a op b /\ marker b (B.byte ty) c) /\
    B.map_entry (image p) a dest alt.
  Definition construct (loop:bool) ty := if loop then BI_loop (OpenLabel.tf ty)
    else BI_block (OpenLabel.tf ty).
  Inductive sequence (p:program) : R.cursor -> list basic_instruction -> R.cursor -> Prop :=
    | empty a : valid p a -> sequence p a [] a
    | next a op b es z :
        valid p a -> flat a op b -> sequence p b es z -> sequence p a (op::es) z
    | nest a (loop:bool) ty c body e d es z :
        valid p a -> header p a (if loop then 3 else 2) ty c d e ->
        sequence p c body e -> marker e 11 d -> sequence p d es z ->
        sequence p a (construct loop ty body::es) z
    | test a ty c yes e alt no last d es z :
        valid p a -> header p a 4 ty c d alt ->
        sequence p c yes e -> flipped e alt no last -> sequence p alt no last ->
        marker last 11 d -> sequence p d es z ->
        sequence p a (BI_if (OpenLabel.tf ty) yes no::es) z.
  Lemma start p a es z : sequence p a es z -> valid p a.
  Proof. now destruct 1. Qed.
  Lemma finish p a es z : sequence p a es z -> valid p z.
  Proof. intro E. induction E;assumption. Qed.
  Lemma distance a x b : marker a x b -> R.pc b=R.pc a+1.
  Proof.
    destruct a as [i [|y ys]];unfold marker;cbn [R.byte R.rest R.pc];try discriminate.
    destruct (_ <? _);[|discriminate]. intro E. inversion E;subst;cbn. lia.
  Qed.
  Lemma forward a x b : marker a x b -> R.pc b<>0.
  Proof. intro E. pose proof (distance _ _ _ E). lia. Qed.
  Lemma header_mapped p m a op ty c d alt :
    immutable p m -> header p a op ty c d alt -> B.map_entry m a d alt.
  Proof.
    intros I [_ E]. unfold B.map_entry. rewrite I by (right;lia). exact E.
  Qed.
End Zones.
