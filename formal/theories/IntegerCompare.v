(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Predicate.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations WasmWord NumericInstruction.
Module IntegerCompare.
  Local Open Scope N_scope.
  Definition key r :=
    match r with
    | ROI_eq=>1 | ROI_ne=>2 | ROI_lt SX_S=>3 | ROI_lt SX_U=>4
    | ROI_gt SX_S=>5 | ROI_gt SX_U=>6 | ROI_le SX_S=>7 | ROI_le SX_U=>8
    | ROI_ge SX_S=>9 | ROI_ge SX_U=>10 end.
  Definition opcode (w:bool) r := (if w then 80 else 69)+key r.
  Definition eq (w:bool) : int w->int w->bool :=
    match w as b return int b->int b->bool with true=>W64.eq | false=>W32.eq end.
  Definition lt (w:bool) : int w->int w->bool :=
    match w as b return int b->int b->bool with true=>W64.lt | false=>W32.lt end.
  Definition ltu (w:bool) : int w->int w->bool :=
    match w as b return int b->int b->bool with true=>W64.ltu | false=>W32.ltu end.
  Lemma same w a b : eq w a b=(raw w a =? raw w b).
  Proof.
    destruct w;cbn [eq];[unfold W64.eq;rewrite <-!raw64|unfold W32.eq;rewrite <-!raw32];
      destruct (Coqlib.zeq _ _);symmetry;[apply N.eqb_eq|apply N.eqb_neq|apply N.eqb_eq|apply N.eqb_neq];lia.
  Qed.
  Lemma less w a b : lt w a b=(signed w (raw w a) <? signed w (raw w b))%Z.
  Proof.
    destruct w;cbn [lt];[unfold W64.lt;rewrite !signed64|unfold W32.lt;rewrite !signed32];
      destruct (Coqlib.zlt _ _);symmetry;[apply Z.ltb_lt|apply Z.ltb_ge|apply Z.ltb_lt|apply Z.ltb_ge];lia.
  Qed.
  Lemma below w a b : ltu w a b=(raw w a <? raw w b).
  Proof.
    destruct w;cbn [ltu];[unfold W64.ltu;rewrite <-!raw64|unfold W32.ltu;rewrite <-!raw32];
      destruct (Coqlib.zlt _ _);symmetry;[apply N.ltb_lt|apply N.ltb_ge|apply N.ltb_lt|apply N.ltb_ge];lia.
  Qed.
  Lemma reverse w a b :
    lt w b a=negb (eq w a b) && negb (lt w a b).
  Proof.
    rewrite !less,same. apply Bool.eq_true_iff_eq.
    rewrite andb_true_iff,!negb_true_iff,N.eqb_neq,Z.ltb_lt,Z.ltb_ge.
    pose proof (bound w a). pose proof (bound w b).
    unfold signed. destruct (N.ltb_spec (raw w a) (half w)),(N.ltb_spec (raw w b) (half w));lia.
  Qed.
  Lemma reverse_u w a b :
    ltu w b a=negb (eq w a b) && negb (ltu w a b).
  Proof.
    rewrite !below,same. apply Bool.eq_true_iff_eq.
    rewrite andb_true_iff,!negb_true_iff,N.eqb_neq,N.ltb_lt,N.ltb_ge. lia.
  Qed.

  Definition eval w r a b := app_relop (Relop_i r) (val w a) (val w b).
  Ltac kinds r := destruct r;try match goal with z:sx |- _ => destruct z end.
  Lemma semantics w r a b :
    eval w r a b=Predicate.answer w (key r) (raw w a) (raw w b).
  Proof.
    unfold Predicate.answer. rewrite <-same,<-less,<-below.
    assert (G:eval w r a b=
      match r with ROI_eq=>eq w a b | ROI_ne=>negb (eq w a b)
      | ROI_lt SX_S=>lt w a b | ROI_lt SX_U=>ltu w a b
      | ROI_gt SX_S=>lt w b a | ROI_gt SX_U=>ltu w b a
      | ROI_le SX_S=>negb (lt w b a) | ROI_le SX_U=>negb (ltu w b a)
      | ROI_ge SX_S=>negb (lt w a b) | ROI_ge SX_U=>negb (ltu w a b) end).
    { destruct w;kinds r;reflexivity. }
    rewrite G,(reverse w a b),(reverse_u w a b),!negb_andb,!negb_involutive.
    kinds r;reflexivity.
  Qed.
  Theorem comparisons w r a b :
    refines (opcode w r) (two (val w a) (val w b))
      (BI_relop (ty w) (Relop_i r)) 3 (ok (VAL_int32 (wasm_bool (eval w r a b)))).
  Proof.
    apply lift;[destruct w;kinds r;reflexivity|destruct w;kinds r;reflexivity|apply rs_relop|].
    assert (F:NumWords.fn (opcode w r)=key r) by (destruct w;kinds r;reflexivity).
    change (NumericPath.contract (opcode w r) (raw w a) (raw w b) 3
             (Linear.raw (VAL_int32 (wasm_bool (eval w r a b)))) 0).
    rewrite boolean,semantics,<-F. apply Predicate.compare;try apply bound;destruct w;kinds r;reflexivity.
  Qed.
End IntegerCompare.
