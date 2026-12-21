(* SPDX-License-Identifier: Apache-2.0 *)
(* Data-independent transfer on an interval. Check the complete read
   footprint, including unaligned accesses straddling either boundary. *)
From WAFER Require Export Correspondence Protection.
From Coq Require Import NArith List Lia Bool.
Import ListNotations Peripheral Snapshot.
Module Footprint.
  Local Open Scope N_scope.
  Section Interval.
    Variables lo hi:N.
    Definition agrees (m s:store):=forall r j,r<>4 \/ j<lo \/ hi<=j -> get m r j=get s r j.
    Definition safe q:=negb (region q=?4) ||
      (address q+N.of_nat (size q)<=?lo) || (hi<=?address q).
    Definition allowed e:=match e with Read q _=>safe q|Write _ _=>true|Failed _=>false end.
    Lemma put_same m s r a v:agrees m s -> agrees (put m r a v) (put s r a v).
    Proof.
      intros H t j G. cbn [put get]. destruct (_ && _);[reflexivity|now apply H].
    Qed.
    Lemma scatter_same m s a n v:agrees m s -> agrees (scatter m a n v) (scatter s a n v).
    Proof.
      revert m s a v. induction n;intros;[assumption|]. cbn [scatter]. now apply IHn,put_same.
    Qed.
    Lemma same_data m s r j : agrees m s -> r<>4 \/ j<lo \/ hi<=j -> data m r j=data s r j.
    Proof. intros A G. unfold data. now rewrite (A r j G). Qed.
    Lemma gather_same m s a n:agrees m s -> a+N.of_nat n<=lo \/ hi<=a ->
      gather m a n=gather s a n.
    Proof.
      intros A. revert a. induction n;intros a B;[reflexivity|].
      cbn [gather]. rewrite (same_data m s 4 a A) by lia. rewrite IHn by lia. reflexivity.
    Qed.
    Lemma check m s a n:agrees m s -> memory_ok m a n=memory_ok s a n.
    Proof. intro H. unfold memory_ok,pages,page_info. now rewrite (same_data m s 0 1 H) by lia. Qed.
    Lemma load code m s q : agrees m s -> safe q=true -> fetch code m q=fetch code s q.
    Proof.
      intros H. destruct q as [r a n f]. unfold safe,fetch. cbn [region address size].
      rewrite !orb_true_iff,negb_true_iff,N.eqb_neq,!N.leb_le. intro L.
      unfold location. rewrite (check _ _ a n H),(key_same m s (fun i=>H 11 i ltac:(lia))).
      destruct r as [|[[[u|u|]|[u|u|]|]|[[u|u|]|[u|u|]|]|]];
        try reflexivity;try (rewrite H by (left;discriminate);reflexivity).
      all:rewrite (gather_same m s a n H) by lia;reflexivity.
    Qed.
    Lemma save mut m s q v u: agrees m s -> change mut m q v=Some u ->
      exists t,change mut s q v=Some t /\ agrees u t.
    Proof.
      intros H. destruct q as [r a n f]. unfold change. cbn [region address size].
      rewrite (check _ _ a n H). unfold pages,limit,page_info.
      rewrite (same_data m s 0 1 H) by lia. rewrite (key_same m s (fun i=>H 11 i ltac:(lia))).
      destruct r as [|[[[x|x|]|[x|x|]|]|[[x|x|]|[x|x|]|]|]];try discriminate;
        match goal with |- context [if ?b then _ else _]=>destruct b;[|discriminate] end;
        intro E;injection E as <-;eexists;(split;[reflexivity|]);
        first [apply put_same|apply scatter_same];assumption.
    Qed.
    Lemma support boot code mut:
      let io:=Protection.limited boot (closed code mut) in
      Correspondence.supports io io agrees allowed.
    Proof.
      constructor;[| |reflexivity].
      - intros m s q u v H K. cbn [Protection.limited closed read].
        destruct (Protection.allowed _ _ q);[|discriminate].
        rewrite (load code m s q H K).
        destruct (fetch code s q);[|discriminate]. intro E. injection E as <- <-. now exists s.
      - intros m s q v u H _. cbn [Protection.limited closed write].
        destruct (Protection.allowed _ _ q);[|discriminate]. now apply save.
    Qed.
    Theorem replay boot code mut k m s l f z:
      let io:=Protection.limited boot (closed code mut) in
      agrees m s -> Closed.run io k m l f=Some z -> forallb allowed (Closed.log z)=true ->
      exists t,Closed.run io k s l f=Some t /\ Correspondence.same agrees z t.
    Proof. exact (Correspondence.trace _ _ _ _ (support boot code mut) k m s l f z). Qed.
  End Interval.
End Footprint.
