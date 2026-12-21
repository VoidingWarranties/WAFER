(* SPDX-License-Identifier: Apache-2.0 *)
(* Extensional correctness of the compiled comparison for the values
   on which the validator compares types, labels, indices or names. *)
From WAFER Require Export TreeGeneric TreeData.
From Wasm Require Import datatypes operations.
From Coq Require Import List NArith Bool Lia.
Module TreeCompare.
  Import Sapling Vine.
  Local Notation inj:=TreeSearch.faithful.
  Lemma positive:inj e_positive.
  Proof.
    intro x. induction x;intros [y|y|] H;try discriminate;try reflexivity;
      injection H as E;f_equal;auto.
  Qed.
  Lemma number:inj e_N.
  Proof.
    intros [|x] [|y] H;try discriminate;try reflexivity.
    injection H as E. f_equal. now apply positive.
  Qed.
  Lemma nat:inj e_nat.
  Proof. intros x y H. exact (Nat2N.inj _ _ (number _ _ H)). Qed.
  Lemma byte:inj e_byte.
  Proof.
    intros x y H. unfold e_byte in H.
    assert (K:Byte.to_N x=Byte.to_N y) by now apply number.
    apply (f_equal Byte.of_N) in K. rewrite !Byte.of_to_N in K. congruence.
  Qed.
  Lemma sequence {A} (a:A->tree):inj a -> inj (e_list a).
  Proof.
    intros E x. induction x as [|v x IH];intros [|w y] H;try discriminate;try reflexivity.
    injection H as F G. now rewrite (E _ _ F),(IH _ G).
  Qed.
  Lemma optional {A} (a:A->tree):inj a -> inj (e_option a).
  Proof.
    intros E [x|] [y|] H;try discriminate;try reflexivity.
    injection H as F. now rewrite (E _ _ F).
  Qed.
  Lemma product {A B} (a:A->tree) (b:B->tree):
    inj a -> inj b -> inj (e_prod a b).
  Proof.
    intros E F [x y] [u v] H. injection H as P Q.
    now rewrite (E _ _ P),(F _ _ Q).
  Qed.
  Lemma vt:inj e_value_type.
  Proof. intros [] [];congruence || discriminate. Qed.
  Lemma mut:inj e_mutability.
  Proof. intros [] [];congruence || discriminate. Qed.
  Lemma sign:inj e_sx.
  Proof. intros [] [];congruence || discriminate. Qed.
  Definition names:=e_list e_byte.
  Lemma label:inj (e_prod names names).
  Proof. apply product;apply sequence,byte. Qed.
  Lemma function:inj e_function_type.
  Proof.
    intros [x y] [u v] H. injection H as P Q.
    now rewrite (sequence _ vt _ _ P),(sequence _ vt _ _ Q).
  Qed.
  Lemma limit:inj e_limits.
  Proof.
    intros [x y] [u v] H. injection H as P Q.
    now rewrite (number _ _ P),(optional _ number _ _ Q).
  Qed.
  Lemma aux:inj e_checker_type_aux.
  Proof. intros [|x] [|y] H;try discriminate;try reflexivity. injection H as F. now rewrite (vt _ _ F). Qed.
  Lemma stack:inj e_checker_type.
  Proof.
    intros [x|x|] [y|y|] H;try discriminate;try reflexivity;injection H as F.
    - now rewrite (sequence _ aux _ _ F).
    - now rewrite (sequence _ vt _ _ F).
  Qed.

  Definition compare:=code_WAFER_TreeSearch_TreeSearch_same.
  Lemma realizes {A} (a:A->tree) b (H:inj a) (K:TreeSearch.test b) s:
    runs (funrep (plain a) (funrep (plain a) (plain e_bool))) b s compare.
  Proof.
    destruct (ok_WAFER_TreeSearch_TreeSearch_same s)
      as [t [E [p [u [T0 G]]]]]. exists t. split;[exact E|].
    exists p,u. split;[exact T0|]. intros x tx ->.
    destruct (G (a x) _ eq_refl) as [w [L [q [v [W D]]]]].
    exists w. split;[exact L|]. exists q,v. split;[exact W|].
    intros y ty ->.
    assert (J:b x y=TreeSearch.same (a x) (a y)).
    { apply Bool.eq_true_iff_eq. rewrite (K x y),TreeSearch.equal. split;[congruence|now apply H]. }
    rewrite J. exact (D (a y) _ eq_refl).
  Qed.
  Definition decision {A} (dec:forall x y:A,{x=y}+{x<>y}) x y:=TreeSearch.chosen (dec x y).
  Lemma correct {A} (dec:forall x y:A,{x=y}+{x<>y}):
    TreeSearch.test (decision dec).
  Proof.
    intros x y. unfold decision,TreeSearch.chosen. destruct (dec x y);split;congruence.
  Qed.
  Lemma equality {A} {a:A->tree} (H:inj a) (dec:forall x y:A,{x=y}+{x<>y}) s:
    runs (funrep (plain a) (funrep (plain a) (plain e_bool))) (decision dec) s compare.
  Proof. now apply realizes,correct. Qed.
  Lemma reflect {X:eqtype.Equality.type} (a:eqtype.Equality.sort X->tree)
    (H:inj a) s:
    runs (funrep (plain a) (funrep (plain a) (plain e_bool))) (@eqtype.eq_op X) s compare.
  Proof.
    apply realizes;[exact H|]. intros x y.
    split;[exact (ssrbool.elimT eqtype.eqP)|intro E;subst;apply eqtype.eq_refl].
  Qed.
  Definition member:=app code_WAFER_TreeSearch_TreeSearch_member compare.
  Lemma membership {A} (a:A->tree) (H:inj a) (dec:forall x y:A,{x=y}+{x<>y}) s:
    runs (funrep (plain a) (funrep (plain (e_list a)) (plain e_bool)))
      (fun x ys=>TreeSearch.chosen (in_dec dec x ys)) s member.
  Proof.
    apply (transport2 _ _ _ _ _ _ _ (TreeSearch.membership (decision dec) (correct dec) dec)).
    exact (use (ok_WAFER_TreeSearch_TreeSearch_member a s) (equality H dec s)).
  Qed.
  Definition dedup:=app code_WAFER_TreeSearch_TreeSearch_distinct compare.
  Lemma nodups {A} (a:A->tree) (H:inj a) (dec:forall x y:A,{x=y}+{x<>y}) s:
    runs (funrep (plain (e_list a)) (plain (e_list a))) (@nodup A dec) s dedup.
  Proof.
    apply (transport _ _ _ _ _ _ (TreeSearch.without_duplicates (decision dec) (correct dec) dec)).
    exact (use (ok_WAFER_TreeSearch_TreeSearch_distinct a s) (equality H dec s)).
  Qed.
  Definition rank:=app code_WAFER_TreeSearch_TreeSearch_index compare.
  Lemma ranking {A} (a:A->tree) (H:inj a) (dec:forall x y:A,{x=y}+{x<>y}) s:
    runs (funrep (plain (e_list a)) (funrep (plain a) (plain e_N))) (@TypeKeys.rank A dec) s rank.
  Proof.
    assert (E:forall xs y,TreeSearch.index (decision dec) xs y=TypeKeys.rank dec xs y).
    { intros xs y. unfold TreeSearch.index,TypeKeys.rank. f_equal.
      induction xs as [|x xs IH];[reflexivity|]. cbn [TreeSearch.place TypeKeys.position].
      unfold decision,TreeSearch.chosen in *. destruct (dec x y);congruence. }
    apply (transport2 _ _ _ _ _ _ _ E).
    exact (use (ok_WAFER_TreeSearch_TreeSearch_index a s) (equality H dec s)).
  Qed.
  Lemma choose {L M:Prop} {d:sumbool L M} {X} {R:rep X} {x y s e f g}
    (E:runs (plain e_bool) (TreeSearch.chosen d) s e)
    (F:runs R x s f) (G:runs R y s g):
    runs R (if d then x else y) s (test (left e) f g).
  Proof.
    apply result in E. destruct d; refine (cause (first _ _ _ E) _); [exact F|exact G].
  Qed.
End TreeCompare.
