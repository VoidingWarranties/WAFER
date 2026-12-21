(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export ToIntClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module FloatTrunc.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module E:=Exponent.
  Module R:=IntRange.
  Module S:=FloatSeed.
  Module T:=Truncate.
  Module B:=FloatFields.
  Module D:=FloatStart.
  Module L:=ToIntClock.
  Definition op (x w u:bool):=(if w then 174 else 168)+(if x then 2 else 0)+flag u.
  Lemma controls x w u :
    let k:=op x w u in
    floating k=true /\ src k=x /\ integer k=w /\ unsigned k=u /\
    to_int k=true /\ from_int k=false /\ S.mul_sign k=false /\
    choice k=(F.special F.ex,F.qnan) /\ D.route k=ToInt.
  Proof. destruct x,w,u;repeat split;reflexivity. Qed.
  Lemma body s x w u a :
    L.active s w u (W.sign x a) (S.power x a) -> s A=S.mant x a ->
    B.special x a=false ->
    conforms s 65 (R.outcome x w u a).
  Proof.
    intros G M H. unfold R.outcome. rewrite H. unfold T.integer. rewrite <-M.
    pose proof (proj2 (S.bounds x a)) as V.
    assert (K:E.valid (S.power x a)) by (unfold E.valid;lia).
    destruct (Z.lt_ge_cases (S.power x a) 0) as [P|P].
    - exact (L.relax _ _ 65 _ (L.early _ _ _ _ _ G K P) ltac:(lia)).
    - destruct (Z.lt_ge_cases 63 (S.power x a)) as [X|X].
      + unfold R.check. rewrite M,(R.large _ _ _ _ (T.overflow _ _ H X)).
        exact (L.relax _ _ 65 _ (L.overflow _ _ (L.live _ _ _ _ _ G)
          (L.exponent _ _ _ _ _ G) K X) ltac:(lia)).
      + exact (L.iterate 62 _ _ _ _ _ G ltac:(lia) ltac:(lia)).
  Qed.
  Lemma calculate x w u a :
    verifies (op x w u) (one (W.val x a)) 66 (R.outcome x w u a).
  Proof.
    intros s G O A0 Y0. destruct (controls x w u) as [P [X [I [U0 [Q [V [K [C0 Z]]]]]]]].
    rewrite <-O in P,X,I,U0,Q,V,K,C0,Z. assert (J:B.has s x Logic.x a) by exact (conj X A0).
    assert (D0:D.invalid s=B.special x a).
    { unfold D.invalid. rewrite Q,(FloatSpecial.ex _ _ _ J),truth_flag. reflexivity. }
    destruct (B.special x a) eqn:H.
    - unfold R.outcome. rewrite H. split;[discriminate|].
      exists (compute F.direct s pins).
      exact (NumericPath.relax _ _ 66 _ _ (D.rejected _ (conj G P) D0) ltac:(lia)).
    - assert (R0:value s (F.special F.ex,F.qnan)=(false,compute F.qnan s pins)).
      { unfold value. cbn [fst snd]. now rewrite (FloatSpecial.ex _ _ _ J),H. }
      destruct (D.slow _ _ _ (conj G P) C0 R0 D0) as [N W0].
      destruct (S.unary _ _ _ _ W0 J V K) as [H0 M E0 F0 _]. rewrite Z in N.
      assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
      apply (L.prefix _ 1 _ 65 _ (tick (or_introl G))).
      apply body;[|exact M|exact H]. constructor;try assumption;
        try (rewrite OP;assumption). rewrite M. apply S.bounds.
  Qed.
  Theorem conversion x w u a :
    refines (op x w u) (one (W.val x a)) (R.inst x w u) 66 (R.outcome x w u a).
  Proof.
    apply lift;[destruct x,w,u;reflexivity|destruct x,w,u;reflexivity|
      apply R.reduces|apply calculate].
  Qed.
End FloatTrunc.
