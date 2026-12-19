(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia.
From Sable Require Export PackReal.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue.
Module NormalClock.
  Module T:=Sticky.
  Module P:=PackClock.
  Module E:=Exponent.
  Local Opaque Clock.next step.
  Local Open Scope N_scope.
  Lemma jam s (v:signal 64) : backed s ->
    compute (U.jam v) s pins=T.jam (compute v s pins).
  Proof.
    intro B0. set (z:=compute v s pins).
    change (z/4 mod 2^62 * 2+flag (negb (field 0 2 z =? 0))=T.jam z).
    rewrite N.mod_small;[now rewrite low|].
    apply N.Div0.div_lt_upper_bound. exact (NumWords.bound _ v s B0).
  Qed.
  Lemma high x : x<2^64 -> field 63 1 x=flag (2^63<=?x).
  Proof.
    intro L. change (x/2^63 mod 2=flag (2^63<=?x)).
    rewrite RoundBits.high by lia. rewrite N.mod_small by exact L. reflexivity.
  Qed.
  Lemma emit s p w b a k :
    P.active s p w b a k -> p<>Finish -> P.row s U.emit_zero ->
    calculated s 2 (W.raw w (W.zero w b)) 0.
  Proof.
    intros [G X D H F0 M K] L J. pose proof (fire _ _ G) as V.
    apply (NumericPath.extend _ 1 _ 1 _ _ (tick V)).
    apply NumWords.finish.
    - apply (proceed _ _ _ G L). P.field_clock J.
    - unfold result. rewrite (frozen _ Op V eq_refl),X. P.field_clock J.
      exact (FloatSpecial.zero s w U.sign b D H).
    - P.field_clock J. exact F0.
  Qed.
  Lemma right s p w b a k :
    P.active s p w b a k -> p<>Finish -> P.row s U.jam_a ->
    P.active (step s) p w b (T.jam a) (k+1).
  Proof.
    intros V L J. eapply P.advance;[exact V|exact L| | | | |];
      destruct V as [G X D H F0 M K];P.field_clock J;try assumption.
    - exact (proj2 (proj2 (proj2 G))).
    - change (compute (U.jam U.a) s pins=T.jam a).
      rewrite (jam s U.a (proj1 G)),<-M. reflexivity.
    - change (clip 13 (s EA+1)=E.enc (k+1)). now rewrite K,E.inc.
  Qed.
  Definition shift:=both (put A (U.shl U.a)) (put EA (Logic.dec U.ea)).
  Lemma left s p w b a k :
    P.active s p w b a k -> p<>Finish -> P.row s shift -> a<2^63 ->
    P.active (step s) p w b (a*2) (k-1).
  Proof.
    intros V L J A0. eapply P.advance;[exact V|exact L| | | | |];
      destruct V as [G X D H F0 M K];P.field_clock J;try assumption.
    - exact (proj2 (proj2 (proj2 G))).
    - change (compute (U.shl U.a) s pins=a*2).
      rewrite Stages.shl. change (compute U.a s pins) with (s A). rewrite M. apply N.mod_small;lia.
    - change (clip 13 (modulus 13+s EA-1)=E.enc (k-1)). now rewrite K,E.dec.
  Qed.
  Lemma switch s p w b a k q :
    P.active s p w b a k -> p<>Finish -> P.row s (Logic.ngoto q) ->
    P.active (step s) q w b a k.
  Proof.
    intros V L J. eapply P.advance;[exact V|exact L| | | | |];
      destruct V as [G X D H F0 M K];P.field_clock J;try assumption. destruct q;reflexivity.
  Qed.

  Definition normal a :=
    if a =? 0 then U.emit_zero else if 2^63 <=? a then U.jam_a
    else if 2^62 <=? a then Logic.ngoto Denorm else shift.
  Lemma normalize s a :
    running s Normal -> s A=a -> P.row s (normal a).
  Proof.
    intros G <- r O X D. rewrite (Stages.once _ _ r G O X D).
    change (Cycle.operation (number Normal)) with U.normalize.
    unfold U.normalize,execute. rewrite !Cycle.if_run.
    change (compute (Logic.is U.a 0) s pins) with (flag (s A =? 0)).
    change (compute (Logic.atbit 63 U.a) s pins) with (field 63 1 (s A)).
    change (compute (inv (Logic.atbit 62 U.a)) s pins) with (1-field 62 1 (s A)).
    unfold normal. rewrite high,!truth_flag by exact (Machine.bound _ (proj1 G) A).
    destruct (s A =? 0);[reflexivity|]. destruct (N.leb_spec (2^63) (s A)) as [L|L];[reflexivity|].
    rewrite (RoundBits.leading _ L). destruct (2^62 <=? s A);reflexivity.
  Qed.
  Definition denormal w a k :=
    if (k <? P.minimum w)%Z then if 1 <? a then U.jam_a else U.emit_zero
    else Logic.ngoto Round.
  Lemma denormalize s w b a k :
    P.active s Denorm w b a k -> E.valid k -> P.row s (denormal w a k).
  Proof.
    intros [G H D F0 X M K] V r O H0 X0.
    rewrite (Stages.once _ _ r G O H0 X0).
    change (Cycle.operation (number Denorm)) with U.denormalize.
    unfold U.denormalize,execute. rewrite !Cycle.if_run.
    change (compute (Mirror.cmp true cGe U.ea U.min_exp) s pins)
      with (flag (negb (Words.signed 13 (s EA) <? Words.signed 13 (compute U.min_exp s pins))%Z)).
    change (compute (Logic.le U.a 1) s pins) with (flag (negb (1 <? s A))).
    rewrite (P.floor _ _ D),K,M,!E.signed,!truth_flag by (pose proof (P.size w);unfold E.valid in *;lia).
    unfold denormal. destruct (k <? P.minimum w)%Z,(1 <? a);reflexivity.
  Qed.
End NormalClock.
