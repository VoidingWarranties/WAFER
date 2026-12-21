(* SPDX-License-Identifier: Apache-2.0 *)
(* A table row in the actual WasmCert reduction relation, with the
   native frame, function block and loop label all in place. *)
From WAFER Require Export TreeSteps.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
From Coq Require Import Relations.Relation_Operators.
Module TreeLoop.
  Import TreeHost TreeControl TreeSteps.
  Local Open Scope N_scope.
  Local Notation hf:=EchoHost.hf.
  Local Notation h:=TreeHost.service.
  Local Opaque TreeHost.store inst TreeWasm.guest word.
  Definition tick:=[atom loop].
  Definition entry k es:=[AI_local 1 (local k) [AI_label 1 [] (es++[value 0])]].
  Definition start k:=entry k tick.
  Definition end_at j:=entry j (if j=?0 then [] else tick).
  Definition frame_at u:=[AI_label 0 tick u].
  Lemma frame_step f {s k es t j ys}:red s (local k) es t (local j) ys ->
    red s f (entry k es) t f (entry j ys).
  Proof.
    intro R. apply r_local. unfold red in *.
    refine (r_label (lh:=LH_rec [] 1 [] (LH_base [] [value 0]) []) R _ _);
      cbn [lfill v_to_e_list seq.cat];reflexivity.
  Qed.
  Lemma inner f vs rest {s k es t j ys}:red s (local k) es t (local j) ys ->
    red s f (entry k (lfill (LH_rec [] 0 tick (LH_base vs rest) []) es))
      t f (entry j (lfill (LH_rec [] 0 tick (LH_base vs rest) []) ys)).
  Proof. intro E. exact (frame_step f (around _ E)). Qed.
  Lemma enter f s k:red s f (start k) s f (entry k (frame_at (to_e_list body))).
  Proof.
    apply frame_step,simple.
    exact (@rs_loop [] body 0 0 [] [] eq_refl eq_refl eq_refl eq_refl).
  Qed.
  Lemma leave f s j:red s f
    (entry j (lfill (LH_rec [] 0 tick (LH_base [] []) []) (if j=?0 then [] else [atom (BI_br O)]))) s f (end_at j).
  Proof.
    unfold end_at. destruct (j=?0);apply frame_step,simple.
    - apply rs_label_const. reflexivity.
    - exact (@rs_br 0 [] tick O [atom (BI_br O)] (LH_base [] []) eq_refl eq_refl eq_refl).
  Qed.
  Definition tail n:=skipn n (to_e_list body).
  Theorem row f k s t z:active k=true ->
    TreeStore.move (instruction k) s=Some (t,z) -> small k z=true ->
    many s f (start k) t f (end_at (next k z)).
  Proof.
    intros A M B. pose proof (proj1 (forallb_forall _ _) TreeHost.table _
      (TreeWasm.contained _ _ A B)) as H.
    cbn [fst snd] in H. unfold line in H.
    rewrite !andb_true_iff,!N.ltb_lt,Bool.eqb_true_iff in H.
    destruct H as [[[[[L Z] F] G] W] Y].
    refine (chain (enter f s k) _).
    refine (chain (inner f [] (tail 1) (get s k)) _).
    refine (chain (inner f [val k] (tail 2) (get s k)) _).
    refine (chain (inner f [val k] (tail 3) (byte s k k 256 (instruction k) F)) _).
    refine (chain (inner f [val k;val (instruction k)] (tail 4) (invoke s k)) _).
    refine (chain (inner f [val k] (tail 4) (mailbox s t k _ z L Z M)) _).
    refine (chain (inner f [] (tail 5) (sum t k z G)) _).
    refine (chain (inner f [] (tail 6) (byte t k (k+z) 0 _ W)) _).
    refine (chain (inner f [] (tail 7) (tee t k (next k z))) _).
    refine (chain (inner f [val (next k z)] (tail 7) (put t k (next k z))) _).
    refine (chain (inner f [] [] (branch t _ Y)) _).
    refine (chain (leave f t (next k z)) _). apply rt_refl.
  Qed.
  Theorem loop_steps f k s j t:span k s j t ->
    many s f (start k) t f (end_at j).
  Proof.
    intro D. induction D.
    - exact (row f _ _ _ _ H H0 H1).
    - eapply concat;[exact IHD1|]. unfold end_at at 1.
      rewrite (proj2 (N.eqb_neq _ _) H). exact IHD2.
  Qed.
  Definition call_frame:=[AI_local 1 (local 0)
    [atom (BI_block (Tf [] [T_i32]) code)]].
  Lemma native_step s f:red s f [AI_invoke 1%nat] s f call_frame.
  Proof.
    exact (@r_invoke_native hf h 1%nat native [] [T_i32] [T_i32] code [] [] 0 1 1
      [val 0] store f (local 0) inst s prepared eq_refl eq_refl eq_refl eq_refl
      eq_refl eq_refl eq_refl eq_refl eq_refl).
  Qed.
  Lemma block_step s f:red s f call_frame s f (start 0).
  Proof.
    apply r_local,r_simple.
    exact (@rs_block [] code 0 1 [] [T_i32] eq_refl eq_refl eq_refl eq_refl).
  Qed.
  Lemma return_step s f:many s f (end_at 0) s f [value 0].
  Proof.
    refine (@TreeSteps.chain s f (end_at 0) s f [AI_local 1 (local 0) [value 0]] s f [value 0] _ _).
    - apply r_local,r_simple,rs_label_const. reflexivity.
    - apply rt_step. change (red s f [AI_local 1 (local 0) [value 0]] s f [value 0]).
      apply r_simple,rs_local_const;reflexivity.
  Qed.
  Definition runs s t:=forall f,@reduce_trans hf h
    (s,store,f,Initial.begin_at [] 1%nat) (t,store,f,[value 0]).
  Theorem execution s t:span 0 s 0 t -> runs s t.
  Proof.
    intros R f. exact (chain (native_step s f) (chain (block_step s f)
      (concat (loop_steps f _ _ _ _ R) (return_step t f)))).
  Qed.
End TreeLoop.
