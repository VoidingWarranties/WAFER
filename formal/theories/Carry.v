(* SPDX-License-Identifier: Apache-2.0 *)
(* Shared 65-bit addition, subtraction and carry. The intermediate bit
   above the architectural width also drives the division recurrence. *)
From WAFER Require Export NumWords.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine NumericPath.
Module Carry.
  Local Open Scope N_scope.
  Definition wide (a b:N) (sub:bool) := if sub then 2^64+a - b else a + b.
  Definition word a b sub := wide a b sub mod 2^64.
  Definition carry a b sub := 2^64 <=? wide a b sub.
  Definition adder a b sub :=
    clip 65 (clip 65 (a+N.lxor b (if truth sub then white 64 else 0))+sub).
  Lemma inverse y : y<2^64 -> N.lxor y (white 64)=2^64-1-y.
  Proof.
    intro L. change (N.lnot y 64=N.ones 64-y). apply N.lnot_sub_low.
    destruct (N.eq_dec y 0);[subst;reflexivity|].
    now apply N.log2_lt_pow2;lia.
  Qed.
  Theorem full a b sub : a<2^64 -> b<2^64 -> sub<2 ->
    adder a b sub=wide a b (truth sub).
  Proof.
    intros X Y0 S. unfold adder,wide,clip. rewrite N.Div0.add_mod_idemp_l.
    change (modulus 65) with (2^65). destruct sub as [|[p|p|]];try lia.
    - change (truth 0) with false. rewrite N.lxor_0_r,N.add_0_r. apply N.mod_small;lia.
    - change (truth 1) with true. rewrite inverse by exact Y0.
      rewrite N.mod_small;lia.
  Qed.
  Lemma total s : backed s ->
    compute U.total s pins=wide (compute U.partial s pins) (compute U.term s pins)
                                  (truth (compute U.do_sub s pins)).
  Proof.
    intro B. change (adder (compute U.partial s pins) (compute U.term s pins)
                    (compute U.do_sub s pins)=wide (compute U.partial s pins)
                    (compute U.term s pins) (truth (compute U.do_sub s pins))).
    apply full;[exact (NumWords.bound _ U.partial _ B)|exact (NumWords.bound _ U.term _ B)|
      exact (NumWords.bound _ U.do_sub _ B)].
  Qed.
  Lemma bound a b sub : a<2^64 -> b<2^64 -> wide a b sub<2^65.
  Proof. intros. unfold wide. destruct sub;lia. Qed.
  Lemma borrow a b : b<2^64 -> carry a b true=(b<=?a).
  Proof. intro B. unfold carry,wide. apply Bool.eq_true_iff_eq. rewrite !N.leb_le. lia. Qed.
  Lemma high z : z<2^65 -> field 64 1 z=flag (2^64<=?z).
  Proof.
    intro L. change ((z/2^64) mod 2=flag (2^64<=?z)).
    rewrite N.mod_small by (apply N.Div0.div_lt_upper_bound;exact L).
    destruct (N.leb_spec (2^64) z).
    - symmetry. apply N.div_unique with (z-2^64);unfold flag;lia.
    - now rewrite N.div_small.
  Qed.
  Lemma sum s : compute U.sum s pins=compute U.total s pins mod 2^64.
  Proof. change (field 0 64 (compute U.total s pins)=compute U.total s pins mod 2^64).
    now rewrite NumWords.low.
  Qed.
  Lemma bit s : backed s ->
    compute U.carry s pins=flag (2^64<=?compute U.total s pins).
  Proof. intro B. exact (high _ (NumWords.bound _ U.total _ B)). Qed.

  Definition mode (s:file) (m:arithmetic) :=
    clear (fun r=>match r with NState=>number m|_=>s r end).
  Lemma at_mode s m : running s m -> s=mode s m.
  Proof.
    intros [[b <-] [_ [_ N]]]. unfold mode. change (clear (saved b)=
      clear (fun r=>match r with NState=>number m|_=>project b r end)).
    apply PhysicalState.same. intros r R. destruct r;try discriminate;try reflexivity. exact N.
  Qed.
  Lemma add s : running s States.Add ->
    compute U.total s pins=wide (s A) (s B) (truth (s Subtract)).
  Proof.
    intro H. rewrite (total _ (proj1 H)),(at_mode _ _ H).
    pose proof (Machine.bound _ (proj1 H) Subtract) as L. change (s Subtract<2) in L.
    change (compute U.do_sub (mode s States.Add) pins) with (N.land 1 (s Subtract)).
    change (mode s States.Add Subtract) with (s Subtract).
    destruct (s Subtract) as [|[p|p|]];try reflexivity;lia.
  Qed.
  Lemma product s : running s Product ->
    compute U.total s pins=s C+(if truth (field 0 1 (s B)) then s A else 0).
  Proof. intro H. rewrite (total _ (proj1 H)),(at_mode _ _ H). reflexivity. Qed.
  Lemma div s : running s Divide ->
    compute U.total s pins=wide (field 0 63 (s A)*2+NumWords.sign (NumWords.wide (s Op)) (s C))
      (s B) true.
  Proof. intro H. rewrite (total _ (proj1 H)),(at_mode _ _ H). reflexivity. Qed.
  Lemma neg s m : running s m -> (m=NegA \/ m=NegB \/ m=ApplySign \/ m=IntegerMag \/ m=Limit) ->
    compute U.total s pins=wide 0 (if number m =? number NegB then s B else s A) true.
  Proof.
    intros H M. rewrite (total _ (proj1 H)),(at_mode _ _ H).
    destruct M as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];reflexivity.
  Qed.
End Carry.
