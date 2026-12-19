(* SPDX-License-Identifier: Apache-2.0 *)
(* Reconcile WasmCert's conditional correction of mathematical modulo
   with truncation toward zero, and isolate the unique overflowing pair. *)
From Sable Require Export DivPath IntegerCompare.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror WasmWord.
Module DivSpec.
  Local Open Scope Z_scope.
  Definition same := @eqtype.eq_op common.Z_eqType.
  Lemma eqz x y : same x y=(x =? y).
  Proof.
    unfold same. destruct (@eqtype.eqP common.Z_eqType x y) as [E|E];symmetry.
    - apply Z.eqb_eq. exact E.
    - apply Z.eqb_neq. exact E.
  Qed.
  Definition correction x y :=
    let r:=x mod y in
    if same r 0 then r else
      if r >=? 0 then if x >=? 0 then r else r-y
      else if x >=? 0 then r-y else r.
  Theorem remainder x y : y<>0 -> correction x y=Z.rem x y.
  Proof.
    intro E. unfold correction. rewrite eqz.
    destruct (Z.eqb_spec (x mod y) 0) as [M|M].
    - rewrite M. symmetry. now apply Z.rem_mod_eq_0.
    - assert (N:Z.rem x y<>0) by (rewrite Z.rem_mod_eq_0;assumption).
      pose proof (Z.quot_rem x y E) as T.
      pose proof (Z.rem_bound_abs x y E) as B.
      destruct (Z.geb_spec x 0) as [X|X].
      + pose proof (Z.rem_nonneg x y E X).
        destruct (Z.geb_spec (x mod y) 0) as [R|R].
        * apply eq_sym. apply Z.mod_unique with (x ÷ y);[|exact T].
          destruct (Z_lt_ge_dec y 0);[pose proof (Z.mod_neg_bound x y ltac:(lia))|];lia.
        * assert (K:y<0) by
            (destruct (Z_lt_ge_dec 0 y);[pose proof (Z.mod_pos_bound x y ltac:(lia))|];lia).
          assert (P:Z.rem x y+y=x mod y) by
            (apply Z.mod_unique with (x ÷ y-1);[lia|nia]). lia.
      + pose proof (Z.rem_nonpos x y E ltac:(lia)).
        destruct (Z.geb_spec (x mod y) 0) as [R|R].
        * assert (K:0<y) by
            (destruct (Z_lt_ge_dec y 0);[pose proof (Z.mod_neg_bound x y ltac:(lia))|];lia).
          assert (P:Z.rem x y+y=x mod y) by
            (apply Z.mod_unique with (x ÷ y-1);[lia|nia]). lia.
        * apply eq_sym. apply Z.mod_unique with (x ÷ y);[|exact T].
          destruct (Z_lt_ge_dec 0 y);[pose proof (Z.mod_pos_bound x y ltac:(lia))|];lia.
  Qed.
  Lemma unique_overflow x y h :
    0<h -> -h<=x<h -> y<>0 ->
    (x ÷ y=h <-> x= -h /\ y= -1).
  Proof.
    intros H X Y0. split.
    - intro P. pose proof (Z.quot_rem x y Y0) as T. rewrite P in T.
      pose proof (Z.rem_bound_abs x y Y0) as U.
      destruct (Z_lt_ge_dec x 0);
        [pose proof (Z.rem_nonpos x y Y0 ltac:(lia))|pose proof (Z.rem_nonneg x y Y0 ltac:(lia))];
        destruct (Z_lt_ge_dec y 0);nia.
    - intros [-> ->]. change (-h ÷ -(1)=h). rewrite Z.quot_opp_opp,Z.quot_1_r;lia.
  Qed.

  Local Open Scope N_scope.
  Lemma zerop w y : y<modulus w -> (signed w y =? 0)%Z=(y =? 0).
  Proof.
    intro Y0. apply Bool.eq_true_iff_eq. rewrite Z.eqb_eq,N.eqb_eq.
    pose proof (pos w). unfold signed. rewrite twice in *.
    destruct (N.ltb_spec y (half w));lia.
  Qed.
  Lemma overflow w x y : x<modulus w -> y<modulus w -> y<>0 ->
    (signed w x ÷ signed w y =? Z.of_N (half w))%Z=
    ((x =? half w) && (y =? modulus w-1)).
  Proof.
    intros X Y0 D. pose proof (pos w).
    assert (P:(0 < Z.of_N (half w))%Z) by (rewrite twice in H;lia).
    assert (K:(-Z.of_N (half w)<=signed w x<Z.of_N (half w))%Z).
    { unfold signed. rewrite twice in *. destruct (N.ltb_spec x (half w));lia. }
    assert (Q:signed w y<>0%Z) by (apply Z.eqb_neq;rewrite zerop by exact Y0;now apply N.eqb_neq).
    apply Bool.eq_true_iff_eq. rewrite Z.eqb_eq,(unique_overflow _ _ _ P K Q),
      andb_true_iff,!N.eqb_eq.
    unfold signed. rewrite twice in *.
    destruct (N.ltb_spec x (half w)),(N.ltb_spec y (half w));lia.
  Qed.
  Lemma magnitude w x : x<modulus w ->
    signed w x=DivPath.signed (negative w x) (DivPath.magnitude w true x).
  Proof.
    intro X. rewrite signed_spec. unfold DivPath.signed,DivPath.magnitude,DivControl.neg.
    destruct (negative w x);cbn [andb];lia.
  Qed.
  Lemma signed_result w r x y : x<modulus w -> y<modulus w -> y<>0 ->
    DivPath.output w true r x y=
      (if r then Z.rem (signed w x) (signed w y) else (signed w x ÷ signed w y)%Z).
  Proof.
    intros X Y0 D. rewrite (magnitude _ _ X),(magnitude _ _ Y0).
    assert (Y1:Z.of_N (DivPath.magnitude w true y)<>0%Z)
      by (pose proof (proj2 (DivPath.lower w true y Y0));lia).
    unfold DivPath.output,DivControl.out,DivPath.signed.
    destruct r,(negative w x),(negative w y);cbn [andb xorb];
      rewrite ?N2Z.inj_quot,?N2Z.inj_rem,?Z.quot_opp_opp,?Z.rem_opp_r,?Z.rem_opp_l,
        ?Z.quot_opp_l,?Z.quot_opp_r by lia;try reflexivity;lia.
  Qed.
  Lemma unsigned_result w r x y :
    DivPath.output w false r x y=
      (if r then (Z.of_N x mod Z.of_N y)%Z else (Z.of_N x/Z.of_N y)%Z).
  Proof.
    change (Z.of_N (if r then x mod y else x/y)=
      (if r then (Z.of_N x mod Z.of_N y)%Z else (Z.of_N x/Z.of_N y)%Z)).
    destruct r;[apply N2Z.inj_mod|apply N2Z.inj_div].
  Qed.

  Definition code (sg r:bool) :=
    let sx:=if sg then SX_S else SX_U in
    Binop_i (if r then BOI_rem sx else BOI_div sx).
  Definition reference_signed w (r:bool) (a b:Z) :=
    if same b 0%Z then None else
    if r then Some (pack w (correction a b))
    else if same (a ÷ b)%Z (Z.of_N (half w)) then None else Some (pack w (a ÷ b)%Z).
  Definition reference_unsigned w (r:bool) z (a b:Z) :=
    if z:bool then None else Some (pack w (if r then (a mod b)%Z else (a/b)%Z)).
  Lemma distribute {A B} (f:A->B) (b:bool) x y :
    option_map f (if b then x else y)=if b then option_map f x else option_map f y.
  Proof. now destruct b. Qed.
  Ltac resolve :=
    cbn [app_binop code val];
    lazymatch goal with
    | |- option_map _ ?e=_ => let z:=eval hnf in e in change e with z
    end;rewrite !distribute;reflexivity.
  Lemma wasm_s w r a b :
    app_binop (code true r) (val w a) (val w b)=
      reference_signed w r (signed w (raw w a)) (signed w (raw w b)).
  Proof.
    destruct w;[rewrite !signed64|rewrite !signed32];destruct r;
      resolve.
  Qed.
  Definition zero (w:bool) : int w :=
    match w as b return int b with true=>W64.zero|false=>W32.zero end.
  Lemma wasm_u w r a b :
    app_binop (code false r) (val w a) (val w b)=
      reference_unsigned w r (raw w b =? 0) (Z.of_N (raw w a)) (Z.of_N (raw w b)).
  Proof.
    assert (Q:raw w (zero w)=0) by (destruct w;reflexivity).
    rewrite <-Q,<-IntegerCompare.same.
    destruct w;[rewrite !raw64|rewrite !raw32];destruct r;
      resolve.
  Qed.

  Definition expected w sg r x y :=
    if DivControl.fault w sg r x y =? 0 then Some (pack w (DivPath.output w sg r x y)) else None.
  Theorem operation w sg r a b :
    app_binop (code sg r) (val w a) (val w b)=expected w sg r (raw w a) (raw w b).
  Proof.
    pose proof (bound w a) as X. pose proof (bound w b) as Y0.
    unfold expected,DivControl.fault,DivControl.overflow. destruct sg.
    - rewrite wasm_s. unfold reference_signed.
      rewrite !eqz,(zerop _ _ Y0). destruct (raw w b =? 0) eqn:E;[reflexivity|].
      apply N.eqb_neq in E. rewrite (signed_result w r _ _ X Y0 E),
        (overflow w _ _ X Y0 E).
      destruct r.
      + rewrite remainder;[reflexivity|].
        apply Z.eqb_neq. now rewrite zerop by exact Y0;apply N.eqb_neq.
      + cbn [andb negb]. destruct ((raw w a =? half w) && (raw w b =? modulus w-1));reflexivity.
    - rewrite wasm_u,unsigned_result. unfold reference_unsigned.
      destruct r,(raw w b =? 0);reflexivity.
  Qed.

  Definition response w sg r x y :=
    let f:=DivControl.fault w sg r x y in
    if f =? 0 then NumericInstruction.ok (pack w (DivPath.output w sg r x y))
    else NumericInstruction.failed f.

  Theorem division w sg r a b :
    NumericInstruction.refines (DivControl.op w sg r)
      (NumericInstruction.two (val w a) (val w b))
      (BI_binop (ty w) (code sg r)) (DivPath.budget w) (response w sg r (raw w a) (raw w b)).
  Proof.
    apply NumericInstruction.lift;
      [destruct w,sg,r;reflexivity|destruct w,sg,r;reflexivity| |].
    - pose proof (operation w sg r a b) as E. unfold expected in E. unfold response.
      destruct (DivControl.fault w sg r (raw w a) (raw w b) =? 0);
        [apply rs_binop_success|apply rs_binop_failure];exact E.
    - intros s O K X Y0. change (s Data=raw w a) in X. change (s Y=raw w b) in Y0.
      assert (V:DivControl.valid s w sg r) by
        (unfold DivControl.valid;rewrite K,X,Y0;split;[reflexivity|split;apply bound]).
      unfold response. rewrite <-X,<-Y0.
      destruct (N.eqb_spec (DivControl.fault w sg r (s Data) (s Y)) 0) as [E|E].
      + cbn [NumericInstruction.conforms]. rewrite raw_pack. exact (DivPath.evaluated _ _ _ _ O V E).
      + split;[exact E|]. exact (DivPath.trapped _ _ _ _ O V E).
  Qed.
End DivSpec.
