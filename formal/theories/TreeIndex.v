(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export TreeBinary.
From Coq Require Import List NArith ZArith Lia.
Module TreeIndex.
  Import Sapling Vine VineFix.

  Definition e_nat x:=e_N (N.of_nat x).
  Definition e_byte x:=e_N (Byte.to_N x).
  Definition identity:=abs (left env).
  Lemma same {A B} (a:A->tree) (b:B->tree) (f:A->B) s:
    (forall x,a x=b (f x)) ->
    runs (funrep (plain a) (plain b)) f s identity.
  Proof.
    intro H. apply lam_data;intro x. apply computed. rewrite <-H. exact (first _ _ _ (ask _)).
  Qed.
  Lemma convert {A B C D} (a:A->tree) (b:B->tree) (c:C->tree) (d:D->tree)
    (f:A->B) (g:C->D) (h:C->A) s p:
    (forall x,a (h x)=c x) -> (forall x,b (f (h x))=d (g x)) ->
    runs (funrep (plain a) (plain b)) f s p ->
    runs (funrep (plain c) (plain d)) g s p.
  Proof.
    intros E G [t [J [k [u [V H]]]]]. exists t. split;[exact J|].
    exists k,u. split;[exact V|]. intros x w W. apply computed.
    unfold plain in W. specialize (H (h x) w). rewrite <-G. apply result,H. exact (eq_trans W (eq_sym (E x))).
  Qed.

  Definition code_Coq_NArith_BinNatDef_N_of_nat:=identity.
  Lemma ok_Coq_NArith_BinNatDef_N_of_nat s:
    runs (funrep (plain e_nat) (plain e_N)) N.of_nat s code_Coq_NArith_BinNatDef_N_of_nat.
  Proof. now apply same. Qed.
  Definition code_Coq_NArith_BinNatDef_N_to_nat:=identity.
  Lemma ok_Coq_NArith_BinNatDef_N_to_nat s:
    runs (funrep (plain e_N) (plain e_nat)) N.to_nat s code_Coq_NArith_BinNatDef_N_to_nat.
  Proof. apply same;intro. unfold e_nat. now rewrite N2Nat.id. Qed.
  Definition code_Coq_Strings_Byte_to_N:=identity.
  Lemma ok_Coq_Strings_Byte_to_N s:
    runs (funrep (plain e_byte) (plain e_N)) Byte.to_N s code_Coq_Strings_Byte_to_N.
  Proof. now apply same. Qed.
  Definition code_Coq_Strings_Byte_of_N:=code_Sable_TreeMath_TreeMath_octet.
  Lemma ok_Coq_Strings_Byte_of_N s:
    runs (funrep (plain e_N) (plain (e_option e_byte))) Byte.of_N s code_Coq_Strings_Byte_of_N.
  Proof.
    eapply (convert e_N (e_option e_N) e_N (e_option e_byte) TreeMath.octet Byte.of_N (fun x=>x));[reflexivity| |exact (ok_Sable_TreeMath_TreeMath_octet s)].
    intro x. rewrite <-TreeMath.unsigned. now destruct (Byte.of_N x).
  Qed.

  Lemma build_e_nat_0 s:runs (plain e_nat) O s (lit T).
  Proof. apply computed;constructor. Qed.
  Lemma build_e_nat_1 s {x p} (H:runs (plain e_nat) x s p):
    runs (plain e_nat) (S x) s (app code_Coq_NArith_BinNatDef_N_succ p).
  Proof.
    apply computed. unfold e_nat. rewrite Nat2N.inj_succ.
    exact (result _ _ _ _ (use (ok_Coq_NArith_BinNatDef_N_succ s)
      (computed e_N (N.of_nat x) _ _ (result _ _ _ _ H)))).
  Qed.
  Lemma choose_e_nat {Y} {R:rep Y} {x s p} (E:runs (plain e_nat) x s p)
    {f q} (F:runs R f (P T s) q)
    {g:nat->Y} {r} (G:forall i,runs R (g i) (P (P T (e_nat i)) s) r):
    runs R (match x with O=>f|S i=>g i end) s
      (bind (app code_Sable_TreeMath_TreeMath_peel p) (test (left env) q r)).
  Proof.
    pose proof (use (ok_Sable_TreeMath_TreeMath_peel s)
      (computed e_N (N.of_nat x) _ _ (result _ _ _ _ E))) as H.
    apply result in H. destruct x as [|i].
    - refine (Vine.store H _).
      match goal with |- runs _ _ ?u _ => refine (cause (first _ _ _ (ask u)) _) end. exact F.
    - rewrite TreeMath.number in H. refine (Vine.store H _).
      match goal with |- runs _ _ ?u _ => refine (cause (first _ _ _ (ask u)) _) end. exact (G i).
  Defined.
End TreeIndex.
Export TreeIndex.
