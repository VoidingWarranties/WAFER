(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export WasmWord.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Words WasmWord NumericInstruction.
Module Bitwise.
  Local Open Scope N_scope.
  Lemma direct x a v :
    NumWords.floating x=false -> IntegerIssue.decode x=IntegerIssue.Direct ->
    NumWords.result x (IntegerIssue.direct_value x (left a) (right a))=Linear.raw v ->
    verifies x a 2 (ok v).
  Proof.
    intros F K E. pose proof (IntegerIssue.direct_contract x (left a) (right a) F K) as T.
    rewrite E in T. exact T.
  Qed.
  Inductive operation := And | Or | Xor.
  Definition op (w:bool) kind := if w then
    match kind with And=>131 | Or=>132 | Xor=>133 end else
    match kind with And=>113 | Or=>114 | Xor=>115 end.
  Definition eval k := match k with And=>N.land | Or=>N.lor | Xor=>N.lxor end.
  Definition evalZ k := match k with And=>Z.land | Or=>Z.lor | Xor=>Z.lxor end.
  Definition binary k := Binop_i (match k with And=>BOI_and | Or=>BOI_or | Xor=>BOI_xor end).
  Lemma natural k a b :
    Z.of_N (eval k a b)=evalZ k (Z.of_N a) (Z.of_N b).
  Proof. destruct k,a,b;reflexivity. Qed.
  Lemma range w k a b : eval k (raw w a) (raw w b)<modulus w.
  Proof.
    pose proof (width_positive w) as Q. apply log_limit;[lia|].
    pose proof (log_bound w a). pose proof (log_bound w b).
    destruct k;cbn [eval].
    - pose proof (N.log2_land (raw w a) (raw w b));lia.
    - rewrite N.log2_lor;lia.
    - pose proof (N.log2_lxor (raw w a) (raw w b));lia.
  Qed.
  Lemma semantics w k a b :
    app_binop (binary k) (val w a) (val w b)=
      Some (pack w (Z.of_N (eval k (raw w a) (raw w b)))).
  Proof.
    rewrite natural. destruct w;[rewrite !raw64|rewrite !raw32];destruct k;reflexivity.
  Qed.
  Theorem logic w k a b :
    refines (op w k) (two (val w a) (val w b)) (BI_binop (ty w) (binary k)) 2
      (ok (pack w (Z.of_N (eval k (raw w a) (raw w b))))).
  Proof.
    apply lift;[destruct w,k;reflexivity|destruct w,k;reflexivity|
      apply rs_binop_success;exact (semantics w k a b)|].
    apply direct;[destruct w,k;reflexivity|destruct w,k;reflexivity|].
    rewrite raw_pack,small by apply range. symmetry.
    transitivity (NumWords.select w (eval k (raw w a) (raw w b))).
    - symmetry. apply select,range.
    - destruct w,k;reflexivity.
  Qed.

  Definition test (w:bool) := if w then 80 else 69.
  Lemma zero32 x : W32.eq W32.zero x=(raw false x =? 0).
  Proof.
    unfold W32.eq. rewrite W32.unsigned_zero,<-raw32.
    destruct (Coqlib.zeq _ _);symmetry;[apply N.eqb_eq|apply N.eqb_neq];lia.
  Qed.
  Lemma zero64 x : W64.eq W64.zero x=(raw true x =? 0).
  Proof.
    unfold W64.eq. rewrite W64.unsigned_zero,<-raw64.
    destruct (Coqlib.zeq _ _);symmetry;[apply N.eqb_eq|apply N.eqb_neq];lia.
  Qed.
  Theorem eqz w a :
    refines (test w) (one (val w a)) (BI_testop (ty w) TO_eqz) 2
      (ok (VAL_int32 (wasm_bool (raw w a =? 0)))).
  Proof.
    apply lift;[destruct w;reflexivity|destruct w;reflexivity| |].
    - destruct w;[rewrite <-zero64;apply rs_testop_i64|rewrite <-zero32;apply rs_testop_i32].
    - apply direct;[destruct w;reflexivity|destruct w;reflexivity|].
      rewrite boolean.
      assert (T:NumWords.result (test w)
            (IntegerIssue.direct_value (test w) (left (one (val w a))) (right (one (val w a)))) =
            NumWords.select w (flag (NumWords.select w (raw w a) =? 0))).
      { destruct w;reflexivity. }
      rewrite T,select by (destruct w;destruct (NumWords.select _ _ =? 0);reflexivity).
      now rewrite select by apply bound.
  Qed.
End Bitwise.
