(* SPDX-License-Identifier: Apache-2.0 *)
(* The four variants of division share the same datapath. Only div_s
   checks MIN/-1. The sign of rem_s follows the dividend. *)
From Sable Require Export DivideClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords.
Module DivControl.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module W:=WasmWord.
  Definition op (w sg r:bool) :=
    (if w then 127 else 109) + (if r then 2 else 0) + (if sg then 0 else 1).
  Definition neg w sg x := sg && W.negative w x.
  Definition out w sg (r:bool) x y :=
    sg && (if r then W.negative w x else xorb (W.negative w x) (W.negative w y)).
  Definition overflow w sg r x y :=
    sg && negb r && (x =? W.half w) && (y =? W.modulus w-1).
  Definition fault w sg r x y :=
    if y =? 0 then 1 else if overflow w sg r x y then 2 else 0.
  Definition valid (s:file) w sg r :=
    s Op=op w sg r /\ s Data<W.modulus w /\ s Y<W.modulus w.
  Lemma preserve s w sg r :
    clocked s -> valid s w sg r -> valid (step s) w sg r.
  Proof.
    intros C0. unfold valid. now rewrite (frozen _ Data C0 eq_refl),(frozen _ Op C0 eq_refl),(frozen _ Y C0 eq_refl).
  Qed.
  Lemma size w sg r : wide (op w sg r)=w.
  Proof. destruct w,sg,r;reflexivity. Qed.
  Lemma fp w sg r : floating (op w sg r)=false.
  Proof. destruct w,sg,r;reflexivity. Qed.
  Lemma is_rem w sg r : DivideClock.take_rem (op w sg r)=r.
  Proof. destruct w,sg,r;reflexivity. Qed.
  Lemma operands s w sg r :
    valid s w sg r ->
    compute I.lhs s pins=s Data /\ compute I.rhs s pins=s Y /\
    compute I.sx s pins=flag (W.negative w (s Data)) /\
    compute I.sy s pins=flag (W.negative w (s Y)).
  Proof.
    intros [E [X Y0]]. unfold I.sx,I.sy. rewrite lhs,rhs,!signbit.
    change (truth (compute I.wide s pins)) with (wide (s Op)).
    rewrite E,size,(W.select _ _ X),(W.select _ _ Y0).
    change (compute Logic.x s pins) with (s Data). change (compute Logic.y s pins) with (s Y).
    now rewrite (W.sign _ _ X),(W.sign _ _ Y0).
  Qed.
  Lemma signs s w sg r :
    valid s w sg r ->
    compute I.negate_x s pins=flag (neg w sg (s Data)) /\
    compute I.negate_y s pins=flag (neg w sg (s Y)) /\
    compute I.negate_result s pins=flag (out w sg r (s Data) (s Y)).
  Proof.
    intro V. destruct (operands _ _ _ _ V) as [_ [_ [X Y0]]].
    destruct V as [E _].
    change (N.land (compute I.signed_div s pins) (compute I.sx s pins)=flag (neg w sg (s Data)) /\
      N.land (compute I.signed_div s pins) (compute I.sy s pins)=flag (neg w sg (s Y)) /\
      N.land (compute I.signed_div s pins)
       (if truth (flag (DivideClock.take_rem (s Op))) then compute I.sx s pins
        else N.lxor (compute I.sx s pins) (compute I.sy s pins))=
       flag (out w sg r (s Data) (s Y))).
    assert (K:compute I.signed_div s pins=flag sg).
    { change (1-field 0 1 (fn (s Op))=flag sg). rewrite E. destruct w,sg,r;reflexivity. }
    rewrite X,Y0,E,is_rem,K,truth_flag. unfold neg,out. destruct (W.negative w (s Data)),
      (W.negative w (s Y)),sg,r;auto.
  Qed.

  Lemma check s w sg r :
    valid s w sg r ->
    compute I.overflow s pins=flag (overflow w sg r (s Data) (s Y)).
  Proof.
    intros [E [X Y0]].
    change (N.land (flag (fn (s Op) =? 6))
      (if wide (s Op)
         then N.land (flag (s Data =? 2^63)) (flag (s Y =? 2^64-1))
         else N.land (flag (field 0 32 (s Data) =? 2^31))
                     (flag (field 0 32 (s Y) =? 2^32-1)))=
        flag (overflow w sg r (s Data) (s Y))).
    rewrite E,size,!low. unfold overflow,clip.
    assert (K:(fn (op w sg r) =? 6)=sg && negb r) by (destruct w,sg,r;reflexivity).
    rewrite K. destruct w;[|rewrite (N.mod_small (s Data) (modulus 32) X),(N.mod_small (s Y) (modulus 32) Y0)];
      rewrite !Addresses.and_flag,andb_assoc;reflexivity.
  Qed.
  Lemma traps s w sg r :
    valid s w sg r ->
    compute I.div_fault s pins=fault w sg r (s Data) (s Y).
  Proof.
    intro V. unfold I.div_fault. rewrite !Addresses.mux_run,Addresses.is_flag,
      (check _ _ _ _ V),(proj1 (proj2 (operands _ _ _ _ V))),!truth_flag. reflexivity.
  Qed.
  Definition after_x (y:bool) := if y then NegB else PreDiv.
  Definition next (f:N) (x y:bool) :=
    if truth f then Finish else if x then NegA else after_x y.
  Lemma issued s w sg r :
    issue s -> valid s w sg r ->
    let f:=fault w sg r (s Data) (s Y) in
    running (step s) (next f (neg w sg (s Data)) (neg w sg (s Y))) /\
    step s A=s Data /\ step s B=s Y /\ step s Count=W.width w /\
    step s Sign=flag (out w sg r (s Data) (s Y)) /\ step s Fault=f.
  Proof.
    intros O V f. pose proof (proj1 V) as E.
    assert (J:IntegerIssue.starting s) by (split;[exact O|rewrite E;apply fp]).
    assert (K:IntegerIssue.decode (s Op)=IntegerIssue.Division)
      by (rewrite E;destruct w,sg,r;reflexivity).
    destruct (operands _ _ _ _ V) as [X [Y0 _]].
    destruct (signs _ _ _ _ V) as [A0 [B0 Z]].
    assert (T:forall a,observation a=false -> a<>State -> a<>Done ->
      step s a=if truth f
        then Mirror.run (put Fault I.div_fault) s pins a (IntegerIssue.seed s a)
        else Mirror.run (Logic.ngoto (if neg w sg (s Data) then NegA else after_x (neg w sg (s Y))))
          s pins a (IntegerIssue.seed s a)).
    { intros a P Q D. rewrite (IntegerIssue.clock _ _ _ J K P Q D).
      cbn [IntegerIssue.action]. unfold U.prepare_div. rewrite !Cycle.if_run,A0,B0,!truth_flag.
      change (truth (compute (Logic.nonzero I.div_fault) s pins))
        with (truth (flag (truth (compute I.div_fault s pins)))).
      rewrite (traps _ _ _ _ V),truth_flag. unfold after_x.
      destruct (neg w sg (s Data)),(neg w sg (s Y));reflexivity. }
    split;[apply arriving;[exact O|]|repeat split];
      rewrite T by (try discriminate;reflexivity);unfold next;
      destruct (truth f) eqn:G;try reflexivity;try exact X;try exact Y0;try exact Z;
      try exact (traps _ _ _ _ V).
    all: try (change ((if wide (s Op) then 64 else 32)=W.width w);
      rewrite E,size;reflexivity).
    - destruct (neg w sg (s Data)),(neg w sg (s Y));reflexivity.
    - unfold truth in G. apply negb_false_iff,N.eqb_eq in G. exact (eq_sym G).
  Qed.
End DivControl.
