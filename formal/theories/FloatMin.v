(* SPDX-License-Identifier: Apache-2.0 *)
(* Min and max must break a zero tie using both sign bits. *)
From Sable Require Export FloatSpecial.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatMin.
  Local Open Scope N_scope.
  Module B:=FloatFields.
  Module O:=FloatOrder.
  Module C:=FloatCompare.
  Module S:=FloatSpecial.
  Definition code (max:bool) := if max then 12 else 11.
  Definition kind (max:bool) := Binop_f (if max then BOF_max else BOF_min).
  Definition sign (max x y:bool):=if max then x && y else x || y.
  Definition select w (max:bool) a b:=
    if O.unordered w a b then W.qnan w else
    if O.zeros w a b then W.zero w (sign max (W.sign w a) (W.sign w b)) else
    if cmp_of_comparison (if max then Cgt else Clt) (O.cmp w a b) then a else b.
  Lemma semantics w max a b :
    app_binop (kind max) (W.val w a) (W.val w b)=Some (W.val w (select w max a b)).
  Proof.
    destruct w,max;destruct a as [x|x|x p X|x m e E],b as [y|y|y q Y0|y n d D];
      try reflexivity;destruct x,y;reflexivity.
  Qed.
  Lemma same w a b : O.zeros w a b=false -> O.equal w a b=true -> W.raw w a=W.raw w b.
  Proof.
    intros Z H. unfold O.equal,O.same_sign in H. rewrite Z in H.
    cbn [orb] in H. rewrite andb_true_iff,!N.eqb_eq in H.
    destruct H as [X Y0]. rewrite !W.word. unfold W.encode. now rewrite X,Y0.
  Qed.
  Lemma pick w max a b :
    W.raw w (select w max a b)=
    if O.unordered w a b then W.raw w (W.qnan w)
    else if O.zeros w a b then W.raw w (W.zero w (sign max (W.sign w a) (W.sign w b)))
    else if xorb (O.less w a b) max then W.raw w a else W.raw w b.
  Proof.
    unfold select. destruct (O.unordered w a b) eqn:U;[reflexivity|].
    destruct (O.zeros w a b) eqn:Z;[reflexivity|]. destruct max;cbv iota.
    - change (cmp_of_comparison Cgt (O.cmp w a b)) with
        (cmp_of_comparison (O.cond ROF_gt) (O.cmp w a b)).
      rewrite O.flags,U. destruct (O.equal w a b) eqn:E,(O.less w a b);try reflexivity.
      all:try (symmetry;now apply same).
    - change (cmp_of_comparison Clt (O.cmp w a b)) with
        (cmp_of_comparison (O.cond ROF_lt) (O.cmp w a b)).
      rewrite O.flags,U. destruct (O.less w a b);reflexivity.
  Qed.

  Definition bits := snd F.min_max.
  Lemma formula s w max a b :
    B.has s w Logic.x a -> B.has s w Logic.y b -> dst (s Op)=w ->
    FloatIssue.fn (s Op)=code max ->
    compute bits s pins=W.raw w (select w max a b).
  Proof.
    intros X Y0 D E.
    assert (Z:compute (Mirror.mux (Logic.is F.fn 11) (bor F.sx F.sy) (band F.sx F.sy)) s pins=
      flag (sign max (W.sign w a) (W.sign w b))).
    { rewrite Addresses.mux_run,S.key,E,truth_flag,Choice.either8,C.and1,
        (S.sx _ _ _ X),(S.sy _ _ _ Y0),Addresses.and_flag,Addresses.or_flag.
      destruct max;reflexivity. }
    assert (L:compute (bxor F.less (Logic.is F.fn 12)) s pins=flag (xorb (O.less w a b) max)).
    { rewrite C.xor1,S.key,E,(C.less _ _ _ _ X Y0),C.xor.
      destruct max;reflexivity. }
    unfold bits. cbn [F.min_max F.fast_value snd].
    rewrite (S.mux _ _ _ _ _ _ (C.unordered _ _ _ _ X Y0)),
      (S.mux _ _ _ _ _ _ (C.zeros _ _ _ _ X Y0)),(S.mux _ _ _ _ _ _ L),
      (S.qnan _ _ D),(FloatSign.x s w a (proj1 X) (proj2 X)),
      (FloatSign.y s w b (proj1 Y0) (proj2 Y0)). rewrite pick.
    destruct (O.unordered w a b),(O.zeros w a b);try reflexivity;exact (S.zero _ _ _ _ D Z).
  Qed.
  Theorem min_max w max a b :
    refines (FloatSign.opcode w (code max)) (two (W.val w a) (W.val w b))
      (BI_binop (W.ty w) (kind max)) 2 (ok (W.val w (select w max a b))).
  Proof.
    apply lift;[destruct w,max;reflexivity|destruct w,max;reflexivity|
      apply rs_binop_success;apply semantics|].
    apply (FloatStart.direct _ _ _ bits);
      [destruct w,max;reflexivity|destruct w,max;reflexivity|destruct w,max;reflexivity|].
    intros s H D V. assert (P:src (s Op)=w) by (rewrite H;destruct w,max;reflexivity).
    apply (formula s w max a b (conj P D) (conj P V));rewrite H;destruct w,max;reflexivity.
  Qed.
End FloatMin.
