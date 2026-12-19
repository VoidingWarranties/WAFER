(* SPDX-License-Identifier: Apache-2.0 *)
(* A fail-closed checker for the complete output of the compiled loader.
   No property of the producer is needed. Rejection does not consume the
   journal, which may contain arbitrary incomplete staging records. *)
From Sable Require Export CatalogBytes.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Receipt.
  Local Open Scope N_scope.
  Module U:=Claims.
  Module D:=Declarations.
  Module J:=Journal.
  Module P:=Compact.
  Definition cap:=32767.
  Definition events:=65536.
  Definition seal:=0x314c4253.
  Definition code r :=
    match r with
    | Install.BadBytes=>1 | Install.Invalid=>2 | Install.Unlinked=>3
    | Install.Segment=>4 | Install.Exhausted=>5 end.
  Record report:=Report {
    halt:N; returned:N; reason:N; position:N; count:N; start:N; size:N;
    journal:list N
  }.
  Fixpoint same (xs ys:list N) :=
    match xs,ys with
    | [],[]=>true
    | x::xs,y::ys=>if x=?y then same xs ys else false
    | _,_=>false end.
  Lemma equal xs ys : same xs ys=true <-> xs=ys.
  Proof.
    revert ys. induction xs as [|x xs IH];intros [|y ys];cbn [same];try (split;congruence).
    destruct (N.eqb_spec x y); [rewrite IH|];split;congruence.
  Qed.
  Definition check (xs:list N) o p :=
    match p with
    | P.Rejected r=>(halt o=?1) && (reason o=?code r) && (position o<=?D.len xs)
    | P.Prepared b _ _ us=>
      let rs:=J.rows b us in let n:=D.len rs in
      (halt o=?0) && (reason o=?seal) && (position o=?0) && (returned o=?count o) &&
      (count o=?n) && (n<=?events) && (start o=?J.start b) && (size o=?D.len xs) &&
      same (journal o) (J.stream rs) end.
  Definition agrees (xs:list N) o p :=
    match p with
    | P.Rejected r=>halt o=1 /\ reason o=code r /\ position o<=D.len xs
    | P.Prepared b _ _ us=>
      let rs:=J.rows b us in
      halt o=0 /\ reason o=seal /\ position o=0 /\ returned o=count o /\
      count o=D.len rs /\ D.len rs<=events /\ start o=J.start b /\ size o=D.len xs /\
      journal o=J.stream rs end.
  Lemma checked xs o p : check xs o p=true <-> agrees xs o p.
  Proof.
    destruct p;cbn [check agrees];
      rewrite !andb_true_iff,!N.eqb_eq,N.leb_le,?equal;tauto.
  Qed.
  Definition certify e xs o :=
    let p:=P.predict e cap xs in if check xs o p then Some p else None.
  Lemma certifies e xs o p :
    certify e xs o=Some p <-> P.predict e cap xs=p /\ agrees xs o p.
  Proof.
    unfold certify. rewrite <-checked. split.
    - destruct (check _ _ _) eqn:E;[|discriminate]. intro T;inversion T;subst;auto.
    - intros [H K]. now rewrite H,K.
  Qed.
  Section Meaning.
    Context {hf:eqtype.Equality.type} (h:host hf) (x:eqtype.Equality.sort (host_state h)).
    Variable s:store_record (eqtype.Equality.sort hf).
    Variable d:Catalog.directory.
    Variable e:U.env.
    Hypothesis sync:U.synced s d e.
    Theorem rejected xs o r : certify e xs o=Some (P.Rejected r) <->
      Install.rejected h s d cap xs r /\ agrees xs o (P.Rejected r).
    Proof.
      rewrite certifies,(P.decides _ _ _ sync). cbn [P.exact].
      rewrite (Install.exact h x). reflexivity.
    Qed.
    Theorem prepared xs o b is es us :
      certify e xs o=Some (P.Prepared b is es us) <->
      (exists vs,Forall2 (U.refers s d e) vs us /\ U.link e (Binary.ast b) is=Some us /\
        Install.accepted h s d cap xs b is es vs (Instantiate.built s (Binary.ast b) vs)) /\
        agrees xs o (P.Prepared b is es us).
    Proof.
      rewrite certifies,(P.decides _ _ _ sync). cbn [P.exact].
      split;intros [[vs [F [E Q]]] G];split;try exact G;exists vs;split;[exact F| |exact F|];
        split;try exact E.
      - apply (Install.exact h x) in Q. exact Q.
      - apply (Install.exact h x). exact Q.
    Qed.
  End Meaning.
End Receipt.
