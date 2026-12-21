(* SPDX-License-Identifier: Apache-2.0 *)
(* Match the concrete numeric opcode table to WasmCert's static typing
   rules in both directions. The stack prefixes can be arbitrary. *)
From WAFER Require Export NumericCatalog.
From Wasm Require Export typing_inversion.
From Coq Require Import List NArith Bool Lia.
Import ListNotations ArithmeticRow ArithmeticTable.
Module OpcodeTyping.
  Definition args u (t:value_type):=if u:bool then [t] else [t;t].
  Definition signature u s t op := forall C ins outs,
    be_typing C [op] (Tf ins outs) <->
    exists pre, ins=pre++args u s /\ outs=pre++[t].
  Ltac base :=
    intros [pre [-> ->]];apply bet_weakening.
  Lemma un t op : unop_type_agree t op -> signature true t t (BI_unop t op).
  Proof.
    intros T C ins outs. split.
    - intro E. apply Unop_typing in E. destruct E as [<- [p X]]. exists p. auto.
    - base. now apply bet_unop.
  Qed.
  Lemma bin t op : binop_type_agree t op -> signature false t t (BI_binop t op).
  Proof.
    intros T C ins outs. split.
    - intro E. apply Binop_typing in E. destruct E as [E [p H]]. exists p. split;[|easy].
      change (ins=outs++[t]) in E. change (outs=p++[t]) in H.
      now rewrite E,H,<-app_assoc.
    - base. now apply bet_binop.
  Qed.
  Lemma test t op : is_int_t t=true -> signature true t T_i32 (BI_testop t op).
  Proof.
    intros T C ins outs. split.
    - intro E. apply Testop_typing in E. destruct E as [p [A [B _]]]. exists p. now split.
    - base. now apply bet_testop.
  Qed.
  Lemma rel t op : relop_type_agree t op -> signature false t T_i32 (BI_relop t op).
  Proof.
    intros T C ins outs. split.
    - apply Relop_typing.
    - base. now apply bet_relop.
  Qed.
  Lemma cv s t op x : (forall C,be_typing C [BI_cvtop t op s x] (Tf [s] [t])) ->
    signature true s t (BI_cvtop t op s x).
  Proof.
    intros T C ins outs. split.
    - intro E. apply Cvtop_typing in E. destruct E as [p [A [B _]]]. exists p. now split.
    - base. apply T.
  Qed.

  Definition typed d:=signature (unary d) (source d) (target d) (inst d).
  Ltac solve_row :=
    cbv beta iota delta [snd typed unary source target inst];
    first [apply un;constructor | apply bin;constructor | apply rel;constructor |
           apply test;reflexivity | apply cv;intro;
             first [apply bet_convert;reflexivity |apply bet_reinterpret;[discriminate|reflexivity]]].
  Lemma reviewed : Forall (fun e:N*row=>typed (snd e)) entries.
  Proof.
    unfold entries. rewrite !Forall_app. repeat split;
      repeat (apply Forall_cons;[solve_row|]);apply Forall_nil.
  Qed.
  Theorem typing x d : NumericCatalog.lookup x=Some d -> typed d.
  Proof.
    intro E. pose proof reviewed as P. rewrite Forall_forall in P.
    exact (P _ (NumericCatalog.present _ _ E)).
  Qed.
End OpcodeTyping.
