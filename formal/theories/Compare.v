(* SPDX-License-Identifier: Apache-2.0 *)
(* Unsatisfiability of the single mismatch literal implies equality of
   every paired bit. A length mismatch or a missing node fails closed. *)
From Sable Require Export Resolution Reference.
From Coq Require Import List Bool.
Import ListNotations Aig Blast.

Module Compare.
  Local Open Scope uint63_scope.
  Fixpoint mismatch (a:Algebra (option int)) (xs ys:list int) (r:option int) :=
    match xs,ys with
    | [],[] => r
    | x::xs,y::ys => mismatch a xs ys (join a r (xor a (Some x) (Some y)))
    | _,_ => None
    end.
  Lemma correct rho a : Sound a (represents rho) ->
    forall xs ys r b z, represents rho r b ->
      mismatch a xs ys r = Some z -> value rho z = false ->
      b = false /\ map (value rho) xs = map (value rho) ys.
  Proof.
    intro A. induction xs as [|x xs IH]; intros [|y ys] r b z H E K;
      cbn [mismatch] in E; try discriminate.
    - subst r. cbn [represents] in H. split; congruence.
    - pose proof (xor_ok _ _ A (Some x) (value rho x) (Some y) (value rho y)
                            eq_refl eq_refl) as X.
      destruct (IH _ _ _ _ (join_ok _ _ A _ _ _ _ H X) E K) as [B L].
      apply orb_false_iff in B as [B M]. split; [exact B|].
      cbn [map]. rewrite L. destruct (value rho x),(value rho y); cbn in M; congruence.
  Qed.
  Definition check gs xs ys bad cert :=
    match mismatch (algebra (Aig.index gs)) xs ys (Some 1) with
    | Some z => (z =? bad) && Resolution.check gs bad cert
    | None => false
    end.
  Theorem equivalent gs xs ys bad cert : check gs xs ys bad cert = true ->
    forall rho, Valuation.wf rho -> sat rho gs ->
      map (value rho) xs = map (value rho) ys.
  Proof.
    unfold check. destruct (mismatch _ _ _ _) as [z|] eqn:E; [|discriminate].
    rewrite andb_true_iff, Uint63.eqb_spec. intros [-> C] rho W S.
    pose proof (implements _ _ W S) as A.
    exact (proj2 (correct _ _ A _ _ _ _ _ (k_ok _ _ A false) E
                          (Resolution.sound _ _ _ C rho W S))).
  Qed.
  Local Opaque Reference.graph Reference.endpoints Cut.edge.
  Definition all_nodes extra := Reference.graph ++ extra.
  Definition verify extra targets bad cert :=
    ordered Cut.last (all_nodes extra) &&
      check (all_nodes extra) Reference.endpoints targets bad cert.
  Theorem circuit extra targets bad cert : verify extra targets bad cert = true ->
    forall rho base, Valuation.wf rho -> sat rho (all_nodes extra) ->
      agrees Cut.last rho base -> map (value rho) targets = Cut.edge base.
  Proof.
    unfold verify. rewrite andb_true_iff. intros [_ H] rho base W S A.
    rewrite <- (equivalent _ _ _ _ _ H _ W S).
    unfold all_nodes,sat in S. apply Forall_app in S as [R _].
    exact (Reference.internal_circuit _ _ W R A).
  Qed.
  Theorem satisfiable extra targets bad cert : verify extra targets bad cert = true ->
    forall base, Valuation.wf base ->
      exists rho, Valuation.wf rho /\ sat rho (all_nodes extra) /\
                  agrees Cut.last rho base /\ map (value rho) targets = Cut.edge base.
  Proof.
    intros H base W.
    pose proof H as T. unfold verify in T. apply andb_true_iff in T as [O _].
    destruct (realizable _ _ O base) as [rho [S A]].
    pose proof (wf_agree Cut.last _ _ eq_refl W A) as R.
    exists rho. split; [exact R|]. split; [exact S|]. split; [exact A|].
    exact (circuit _ _ _ _ H _ _ R S A).
  Qed.
End Compare.
