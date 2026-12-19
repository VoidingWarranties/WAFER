(* SPDX-License-Identifier: Apache-2.0 *)
(* Elementary equivalent forms with a single structural recursion.
   Keep indices binary, even if the specification uses Coq naturals. *)
From Coq Require Import NArith ZArith Lia.
Module TreeMath.
  Fixpoint sum x y {struct x}:=match x,y with
    | xI p,xI q=>xO (Pos.succ (sum p q))
    | xI p,xO q|xO p,xI q=>xI (sum p q)
    | xO p,xO q=>xO (sum p q)
    | xI p,xH|xH,xI p=>xO (Pos.succ p)
    | xO p,xH|xH,xO p=>xI p
    | xH,xH=>xO xH end.
  Lemma addition x y:sum x y=Pos.add x y.
  Proof.
    revert y. induction x as [x IH|x IH|];intros [y|y|];
    cbn [sum Pos.add];rewrite ?IH,?Pos.add_carry_spec;reflexivity.
  Qed.
  Definition subtract x y:=Z.to_N (Z.of_N x-Z.of_N y).
  Lemma subtraction x y:subtract x y=N.sub x y.
  Proof. unfold subtract. rewrite Z2N.inj_sub by lia. now rewrite !N2Z.id. Qed.
  Local Open Scope N_scope.
  Definition peel x:=match x with N0=>None|_=>Some (N.pred x) end.
  Lemma number n:peel (N.of_nat (S n))=Some (N.of_nat n).
  Proof.
    rewrite Nat2N.inj_succ. unfold peel.
    assert (K:N.succ (N.of_nat n)<>0) by lia.
    destruct (N.succ (N.of_nat n)) eqn:E;[contradiction|]. now rewrite <-E,N.pred_succ.
  Qed.
  Definition octet x:=if x<?256 then Some x else None.
  Lemma unsigned x:option_map Byte.to_N (Byte.of_N x)=octet x.
  Proof.
    unfold octet. destruct (Byte.of_N x) eqn:E.
    - cbn [option_map]. destruct (N.ltb_spec x 256);[now rewrite (@Byte.to_of_N _ _ E)|].
      assert (Byte.of_N x=None) by (apply Byte.of_N_None_iff;lia). congruence.
    - apply Byte.of_N_None_iff in E. destruct (N.ltb_spec x 256);[lia|reflexivity].
  Qed.
  Definition bits32 (z:Z):=Z.to_N (z mod 4294967296)%Z.
  Definition bits64 (z:Z):=Z.to_N (z mod 18446744073709551616)%Z.
  Definition functions:=(sum,subtract,peel,octet,bits32,bits64).
End TreeMath.
