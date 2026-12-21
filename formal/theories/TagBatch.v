(* SPDX-License-Identifier: Apache-2.0 *)
(* Apply hosted observations to the existing WG boot proofs. A module
   with an empty catalog belongs to the independent closed replay. *)
From WAFER Require Export TagCases.
From Coq Require Import List NArith Bool.
Import ListNotations.
Module TagBatch.
  Local Open Scope N_scope.
  Inductive outcome:=
    | Independent
    | Rejection (why:Install.reason)
    | Session (published:bool) (rs:list EchoCheck.observation).
  Definition test e p:=match p with
    | Independent=>RapidBoot.count e=?0
    | Rejection r=>(0<?RapidBoot.count e) && (RapidBoot.result e=?1+Receipt.code r)
    | Session visible rs=>(0<?RapidBoot.count e) && EchoCheck.test e rs &&
      TagSystem.ordinary rs && Bool.eqb (TagCases.release rs) visible
    end.
  Definition verified e p:=
    RapidBoot.verified e /\
    match p with
    | Independent=>RapidBoot.count e=0
    | Rejection r=>0<RapidBoot.count e /\ TagCases.refusal e r
    | Session visible rs=>0<RapidBoot.count e /\ TagSystem.example e rs /\
      forall g a ds last,TagSystem.actual e g rs a ds last -> Bench.published last visible
    end.
  Lemma single e p:RapidBoot.verified e -> test e p=true -> verified e p.
  Proof.
    intro V. unfold verified. intro H. split;[exact V|].
    destruct p as [|r|v rs];cbn [test] in H.
    - now apply N.eqb_eq.
    - rewrite andb_true_iff,N.ltb_lt,N.eqb_eq in H. split;[exact (proj1 H)|].
      exact (TagCases.deny _ _ V (proj2 H)).
    - rewrite !andb_true_iff,N.ltb_lt,Bool.eqb_true_iff in H.
      destruct H as [[[N T] O] <-]. split;[exact N|]. split.
      + exact (TagSystem.certify _ _ V T O).
      + intros g a ds last U. destruct V as [X [J [Y _]]].
        exact (TagCases.publication _ _ _ _ _ _ (conj X (conj J Y)) U).
  Qed.
  Fixpoint check es ps:=match es,ps with
    | [],[]=>true
    | e::es,p::ps=>test e p && check es ps
    | _,_=>false end.
  Theorem certify es ps:Forall RapidBoot.verified es -> check es ps=true ->
    Forall2 verified es ps.
  Proof.
    intro A. revert ps. induction A as [|e es V Y IH];destruct ps as [|p ps];
      cbn [check];intro H;try discriminate;[constructor|].
    apply andb_true_iff in H as [T F]. constructor;[exact (single _ _ V T)|now apply IH].
  Qed.
End TagBatch.
