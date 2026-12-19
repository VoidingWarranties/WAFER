(* SPDX-License-Identifier: Apache-2.0 *)
(* Function entry: argument order, implicit label and allocation.
   A trap after a partial allocation cannot enter guest code. *)
From Sable Require Export ClearLocals.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module NativeCall.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Module F:=FrameClock.
  Module Z0:=ClearLocals.
  Definition arguments snap fp xs :=
    forall j v,nth_error xs j=Some v -> Snapshot.get snap 2 (fp+N.of_nat j)=Some (Linear.raw v).
  Lemma order snap fp args vs :
    Operands.stack snap (fp+N.of_nat (length args)) (rev args++vs) -> arguments snap fp args.
  Proof.
    induction args using rev_ind;[intros _ [] v H;discriminate|].
    rewrite rev_app_distr,app_length,Nat2N.inj_add. cbn [rev app].
    intros [_ [X T]]. replace (fp+(N.of_nat (length args)+N.of_nat (length [x]))-1)
      with (fp+N.of_nat (length args)) in X,T by (cbn [length];lia).
    intros j v E. destruct (Nat.lt_ge_cases j (length args)) as [H|H].
    - rewrite nth_error_app1 in E by exact H. exact (IHargs T _ _ E).
    - rewrite nth_error_app2 in E by exact H. destruct (j-length args)%nat as [|[|k]] eqn:D;
        try discriminate. inversion E;subst. now replace j with (length args) by lia.
  Qed.
  Lemma nested snap s d args vs :
    F.room s d -> s CP<>0 -> F.args d=N.of_nat (length args) ->

    Operands.stack snap (s SP) (rev args++vs) -> arguments snap (F.first s d) args.
  Proof. intros [_ L] H A T. apply (order _ _ _ vs). unfold F.first,F.height in *. rewrite (proj2 (N.eqb_neq (s CP) 0) H) in *. replace (s SP-F.args d+N.of_nat (length args)) with (s SP) by lia. exact T. Qed.
  Definition frame xs ts i:=Build_frame (xs++n_zeros ts) i.
  Definition after snap s d n:=Z0.clear (F.make snap s d) (F.height s d) n.
  Lemma initialized snap s d xs ts i t :
    F.room s d -> F.args d=N.of_nat (length xs) ->
    arguments snap (F.first s d) xs ->
    t FP=F.first s d -> t SP=F.height s d+N.of_nat (length ts) ->
    Variables.locals (after snap s d (length ts)) t (t SP) (frame xs ts i).
  Proof.
    intros [_ L] A T X H. unfold Variables.locals,after. cbn [frame f_locs].
    rewrite X,H. split.
    - rewrite app_length,(proj1 (Z0.zeros ts)),Nat2N.inj_add. unfold F.first. lia.
    - intros j v E. rewrite Z0.contents. cbn [N.eqb andb].
      destruct (Nat.lt_ge_cases j (length xs)) as [J|J].
      + rewrite nth_error_app1 in E by exact J.
        assert (U:(F.height s d <=? F.first s d+N.of_nat j)=false)
          by (apply N.leb_gt;unfold F.first;lia).
        rewrite U. unfold F.make. rewrite Snapshot.distinct by lia. exact (T _ _ E).
      + rewrite nth_error_app2 in E by exact J.
        pose proof (Variables.present _ _ _ E) as W. unfold Variables.indexed in W.
        rewrite (proj1 (Z0.zeros ts)) in W. rewrite (proj2 (Z0.zeros ts) _ _ E).
        rewrite (proj2 (N.leb_le (F.height s d) (F.first s d+N.of_nat j)) ltac:(unfold F.first;lia)),
          (proj2 (N.ltb_lt (F.first s d+N.of_nat j) (F.height s d+N.of_nat (length ts))) ltac:(unfold F.first;lia)). reflexivity.
  Qed.

  Lemma start rom mut snap s :
    ordinary s -> s State=number Enter -> s PC<>0 ->
    path rom mut snap s 1 snap (step s) /\ ordinary (step s) /\
    step s State=number Clear /\ step s Aux=s Aux /\ step s SP=s SP /\ fixed s (step s).
  Proof.
    intros O S D. destruct (M.single rom mut snap _ _ O S ltac:(M.free_state)) as [T G].
    assert (J:M.row s (execute (Logic.goto Clear) s pins)).
    { intros r U H. rewrite (M.phase _ _ O S ltac:(M.free_state) r U H).
      change (Cycle.controller (number Enter)) with
        (either (Logic.is B.pc 0)
           (B.write Host B.idx 7 (cat (lit 32 0) (cat B.sp B.fp)) ImportCall) (Logic.goto Clear)).
      unfold execute. rewrite Cycle.if_run.
      change (compute (Logic.is B.pc 0) s pins) with (flag (s PC =? 0)).
      now rewrite truth_flag,(proj2 (N.eqb_neq _ _) D). }
    split;[exact T|]. split;[exact G|]. split;[M.fields J|]. split;[M.fields J|].
    split;[M.fields J|M.fixed_row J].
  Qed.

  Definition effect rom mut snap s d xs ts i a :=
    let h:=F.height s d in let n:=length ts in
    let k:=Z0.count h n in let out:=after snap s d k in
    exists t,path rom mut snap s (29+Z0.cost k) out t /\
      t CP=s CP+1 /\ t BP=t CP /\ t FP=F.first s d /\ t SP=h+N.of_nat k /\
      F.limits s t /\ Snapshot.get out 3 (s CP)=Some (F.saved s d) /\
      (if Z0.fits h n then k=n /\ at_pc rom out t a (t SP) [] /\
        Variables.locals out t (t SP) (frame xs ts i)
       else t State=number Halt /\ t Status=9).
  Theorem enter rom mut snap s d xs ts i a :
    ordinary s -> s State=number Call -> F.provided snap (s Aux) d ->
    F.args d=N.of_nat (length xs) -> F.locals d=N.of_nat (length ts) ->
    F.entry d=Reader.pc a -> CodePort.valid rom a -> Reader.pc a<>0 ->
    arguments snap (F.first s d) xs ->
    if F.full s d then trapped rom mut snap s 15 9 else effect rom mut snap s d xs ts i a.
  Proof.
    intros O S D X L E V N0 A.
    pose proof (F.call_frame rom mut _ _ _ O S D) as R0.
    destruct (F.full s d) eqn:U;[exact R0|].
    apply (F.fit _ _ (proj1 O)) in U.
    destruct R0 as [a0 [T [G [H [F0 K0 C0 B0 P0 A0 W0]]]]].
    unfold F.remaining in A0. rewrite E,(proj2 (N.eqb_neq _ _) N0),L in A0.
    destruct (start rom mut (F.make snap s d) _ G H ltac:(lia)) as
      [T1 [G1 [H1 [A1 [K1 W1]]]]].
    pose proof (Z0.run (length ts) rom mut (F.make snap s d) _ G1 H1 ltac:(lia)) as Q.
    rewrite K1,K0 in Q. destruct Q as [t [T2 [G2 [H2 [K2 W2]]]]].
    destruct (Retire.trans _ _ _ W1 W2) as [[C2 [F2 [B2 R2]]] P2].
    unfold effect. exists t. split.
    - exact (join _ _ _ _ _ _ _ _ _ _ (join _ _ _ _ _ _ _ _ _ _ T T1) T2).
    - split;[lia|]. split;[lia|]. split;[lia|]. split;[exact K2|].
      split;[exact (F.limit_trans _ _ _ W0 R2)|].
      split;[unfold after;rewrite Z0.contents;exact (Snapshot.written _ _ _ _)|].
      destruct (Z0.fits (F.height s d) (length ts)) eqn:Y0;[|exact H2].
      apply N.leb_le in Y0.
      assert (K:Z0.count (F.height s d) (length ts)=length ts)
        by (unfold Z0.count;apply Nat.min_l;lia).
      rewrite K in *. split;[reflexivity|]. split.
      + constructor;[constructor;[exact G2|exact H2|lia|split;[exact V|lia]]|now rewrite N.add_0_r|exact I].
      + exact (initialized snap s d xs ts i t U X A ltac:(lia) K2).
  Qed.

  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (caller:datatypes.frame).
    Definition reduces ins out:=@reduce hf h hs st caller ins hs st caller out.
    Theorem invoke rom mut snap s d xs ts i a addr t1 t2 es :
      nth_error (s_funcs st) addr=Some (FC_func_native i (Tf t1 t2) ts es) ->
      length t1=length xs -> N.of_nat (length t2)=flag (F.result d) ->
      ordinary s -> s State=number Call -> F.provided snap (s Aux) d ->
      F.args d=N.of_nat (length xs) -> F.locals d=N.of_nat (length ts) ->
      F.entry d=Reader.pc a -> CodePort.valid rom a -> Reader.pc a<>0 ->
      arguments snap (F.first s d) xs ->
      let m:=length t2 in let f:=frame xs ts i in
      let mid:=[AI_local m f [AI_basic (BI_block (Tf [] t2) es)]] in
      reduces (seq.cat (v_to_e_list xs) [AI_invoke addr]) mid /\
      reduces mid [AI_local m f [AI_label m [] (to_e_list es)]] /\
      N.of_nat m=flag (F.result d) /\
      (if F.full s d then trapped rom mut snap s 15 9 else effect rom mut snap s d xs ts i a).
    Proof.
      intros I H G O S D X L E V N0 A m f mid. split.
      - exact (@r_invoke_native hf h addr _ _ _ ts es _ xs _ _ _ (n_zeros ts) st caller f i hs
          I eq_refl eq_refl eq_refl eq_refl H eq_refl eq_refl eq_refl eq_refl).
      - split.
        + apply r_local,r_simple. exact (@rs_block [] es 0 m [] t2 eq_refl eq_refl eq_refl eq_refl).
        + exact (conj G (enter rom mut snap s d xs ts i a O S D X L E V N0 A)).
    Qed.
  End Semantics.
End NativeCall.
