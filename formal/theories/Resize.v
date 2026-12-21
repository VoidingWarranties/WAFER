(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List NArith ZArith Bool Lia Reals.Reals Psatz.
From Flocq Require Import Core.Core IEEE754.Binary.
From WAFER Require Export FloatReal.
Import ListNotations Mirror Words PhysicalState Machine NumericPath NumWords FloatIssue NumericInstruction.
Module Resize.
  Module P:=PackClock.
  Module R0:=FloatReal.
  Module V:=PackReal.
  Module T:=Sticky.
  Module B:=FloatFields.
  Module S:=FloatSeed.
  Module D:=FloatStart.
  Module X:=FloatSpecial.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition op (u:bool):=if u then 182 else 187.
  Definition inst u:=BI_cvtop (W.ty (negb u)) CVO_convert (W.ty u) None.
  Definition output (u:bool) : W.t u->W.t (negb u):=
    match u as t return W.t t->W.t (negb t) with
      true=>wasm_demote | false=>wasm_promote end.
  Definition route:=F.select F.nx (F.fast_value F.qnan)
    (F.select (F.special F.ex) (F.fast_value (F.infinity F.sx)) F.delayed).
  Lemma controls u :
    let k:=op u in floating k=true /\ dst k=negb u /\ src k=u /\
    to_int k=false /\ from_int k=false /\ S.mul_sign k=false /\
    choice k=route /\ D.route k=Normal.
  Proof. destruct u;repeat split;reflexivity. Qed.
  Lemma ordinary u a :
    B.special u a=false ->
    V.result (negb u) (W.sign u a) (T.real (S.mant u a) (S.power u a)) (output u a).
  Proof.
    intro H. assert (F0:V.finite u a=true) by (rewrite R0.finite,H;reflexivity).
    rewrite (R0.initial _ _ F0).
    destruct u,a;try discriminate;[exact (R0.converted true false
      (fun _=>Wasm_float.Float32.unspec_nan_nan) _ F0)|
      exact (R0.converted true false (fun _=>Wasm_float.Float32.unspec_nan_nan) _ F0)|
      exact (R0.converted false true (fun _=>Wasm_float.Float64.unspec_nan_nan) _ F0)|
      exact (R0.converted false true (fun _=>Wasm_float.Float64.unspec_nan_nan) _ F0)].
  Qed.
  Lemma special u a :
    B.special u a=true ->
    output u a=if W.nan u a then W.qnan (negb u) else W.infinity (negb u) (W.sign u a).
  Proof.
    destruct u,a;try discriminate;intro H;try reflexivity.
    - unfold output,wasm_demote. destruct (Wasm_float.Float64.is_canonical _);reflexivity.
    - unfold output,wasm_promote. destruct (Wasm_float.Float32.is_canonical _);reflexivity.
  Qed.
  Lemma decision s u a : dst (s Op)=negb u -> B.has s u Logic.x a ->
    value s route=(B.special u a,if B.special u a then W.raw (negb u) (output u a)
                                      else compute F.qnan s pins).
  Proof.
    intros H D0. unfold route. rewrite (X.branch _ _ _ _ _ (X.nx _ _ _ D0)),
      (X.branch _ _ _ _ _ (X.ex _ _ _ D0)).
    destruct (B.special u a) eqn:V0.
    - rewrite (special u a V0). destruct (W.nan u a).
      + unfold value. cbn [fst snd F.fast_value]. now rewrite (X.qnan _ _ H).
      + unfold value. cbn [fst snd F.fast_value].
        exact (f_equal (pair true) (X.infinity s _ _ _ H (X.sx _ _ _ D0))).
    - unfold B.special in V0. apply orb_false_iff in V0. now rewrite (proj1 V0).
  Qed.

  Lemma calculate u a :
    verifies (op u) (one (W.val u a)) 130 (ok (W.val (negb u) (output u a))).
  Proof.
    intros s G O A0 Y0. destruct (controls u) as [P0 [T0 [I0 [U0 [Q [H [C0 Z]]]]]]].
    rewrite <-O in P0,T0,I0,U0,Q,H,C0,Z.
    assert (J:B.has s u Logic.x a) by exact (conj I0 A0).
    pose proof (decision _ _ _ T0 J) as E0.
    destruct (B.special u a) eqn:L.
    - eapply NumericPath.relax;[exact (D.bypass _ _ _ _ G eq_refl P0 U0 C0 E0)|lia].
    - assert (V0:D.invalid s=false) by (unfold D.invalid;now rewrite U0).
      destruct (D.slow _ _ _ (conj G P0) C0 E0 V0) as [K J0]. rewrite Z in K.
      destruct (S.unary _ _ _ _ J0 J Q H) as [W0 M E1 F0 _].
      assert (OP:step s Op=s Op) by exact (frozen _ Op (or_introl G) eq_refl).
      apply (NumericPath.extend _ 1 _ 129 _ _ (tick (or_introl G))).
      refine (Normalize.exact _ _ _ _ _ _ _ _ (ordinary u a L)).
      + constructor;try assumption;now rewrite OP.
      + pose proof (S.bounds u a). lia.
  Qed.
  Theorem conversion u a :
    refines (op u) (one (W.val u a)) (inst u) 130 (ok (W.val (negb u) (output u a))).
  Proof.
    apply lift;[destruct u;reflexivity|destruct u;reflexivity|
      apply rs_convert_success;destruct u;reflexivity|apply calculate].
  Qed.
End Resize.
