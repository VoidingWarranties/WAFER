(* SPDX-License-Identifier: Apache-2.0 *)
(* Mapping of indices to initialized slots. The controller directs
   aliased globals to a single word, including mutable imports. *)
From Sable Require Export VariableClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire MemoryStep.
Module Variables.
  Local Open Scope N_scope.
  Module V:=VariableClock.
  Module P:=StackPut.
  Definition indexed {A} (xs:list A) i := (i<length xs)%nat.
  Lemma present {A} (xs:list A) i v :
    nth_error xs i=Some v -> indexed xs i.
  Proof. intro E. apply nth_error_Some. rewrite E. discriminate. Qed.
  Lemma lookup_set {A} (xs:list A) j y :
    indexed xs j -> length (seq.set_nth y xs j y)=length xs /\
    forall i,nth_error (seq.set_nth y xs j y) i=if Nat.eqb i j then Some y else nth_error xs i.
  Proof.
    unfold indexed. revert xs. induction j as [|j IH];intros [|x xs] H;cbn [length] in H;try lia.
    - split;[reflexivity|]. intros [|i];reflexivity.
    - destruct (IH xs ltac:(lia)) as [L K]. split.
      + cbn [seq.set_nth length]. now rewrite L.
      + intros [|i];[reflexivity|apply K].
  Qed.
  Definition locals snap (s:file) base f :=
    s FP+N.of_nat (length (f_locs f))=base /\
    forall j v,nth_error (f_locs f) j=Some v ->
      Snapshot.get snap 2 (s FP+N.of_nat j)=Some (Linear.raw v).
  Definition changed f j v := Build_frame (seq.set_nth v (f_locs f) j v) (f_inst f).
  Lemma place snap s base f j :
    locals snap s base f -> indexed (f_locs f) j -> V.place false s (N.of_nat j) base.
  Proof. intros [H _] J. right. unfold V.slot,indexed in *. lia. Qed.
  Lemma saved snap s base f j v t :
    locals snap s base f -> indexed (f_locs f) j -> Pop.context s t ->
    locals (V.updated false s snap (N.of_nat j) v) t base (changed f j v).
  Proof.
    intros [A F] L H. unfold locals. cbn [changed f_locs].
    destruct (lookup_set _ _ v L) as [B E]. rewrite (V.height _ _ H),B.
    split;[exact A|]. intros i a G. rewrite E in G. destruct (Nat.eqb_spec i j).
    - inversion G;subst. apply Snapshot.written.
    - unfold V.updated,ObjectPort.written. rewrite Snapshot.distinct;[exact (F _ _ G)|].
      right. change (s FP+N.of_nat j<>s FP+N.of_nat i). lia.
  Qed.
  Lemma preserved snap snap' s t base f :
    locals snap s base f -> Pop.context s t -> Operands.intact snap snap' base ->
    locals snap' t base f.
  Proof.
    intros [H A] K T. unfold locals. rewrite (V.height _ _ K). split;[exact H|].
    intros j v E. pose proof (present _ _ _ E) as L. unfold indexed in L.
    rewrite T by (try discriminate;right;lia). exact (A _ _ E).
  Qed.
  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf) (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame).
    Definition step ins st' f' out := @reduce hf h hs st f ins hs st' f' out.
    Lemma set_local j v :
      indexed (f_locs f) j ->
      step [const v;AI_basic (BI_set_local j)] st (changed f j v) [].
    Proof.
      intro I. apply r_set_local with v;try reflexivity.
      apply (ssrbool.introT ssrnat.ltP);exact I.
    Qed.
    Definition effects tee j v :=
      if tee:bool then
        step [const v;AI_basic (BI_tee_local j)] st f [const v;const v;AI_basic (BI_set_local j)] /\
        step [const v;const v;AI_basic (BI_set_local j)] st (changed f j v) [const v]
      else step [const v;AI_basic (BI_set_local j)] st (changed f j v) [].
    Lemma set_or_tee tee j v : indexed (f_locs f) j -> effects tee j v.
    Proof.
      intro I. destruct tee;[|exact (set_local _ _ I)]. split.
      - apply r_simple,rs_tee_local. reflexivity.
      - exact (@r_label hf h st f _ _ _ _ _ _ 0 (LH_base [v] []) hs hs
          (set_local j v I) eq_refl eq_refl).
    Qed.
  End Semantics.

  Definition key snap j := Snapshot.global_key snap (N.of_nat j).
  Definition routing snap inst :=
    forall i j a b,nth_error (inst_globs inst) i=Some a ->
      nth_error (inst_globs inst) j=Some b -> (key snap i=key snap j <-> a=b).
  Definition globals {H:Type} snap (st:store_record H) inst :=
    routing snap inst /\
    forall j k,nth_error (inst_globs inst) j=Some k ->
      exists g,nth_error (s_globals st) k=Some g /\
        Snapshot.get snap 5 (key snap j)=Some (Linear.raw (g_val g)).
  Lemma transfer {H} m out (s:store_record H) i :
    globals m s i ->
    (forall a,Snapshot.get out 11 a=Snapshot.get m 11 a) ->
    (forall a,Snapshot.get out 5 a=Snapshot.get m 5 a) ->
    globals out s i.
  Proof.
    intros [D V] A B. split.
    - intros l j x y E G. unfold key. rewrite !(Snapshot.key_same _ _ A).
      exact (D _ _ _ _ E G).
    - intros j k K. destruct (V _ _ K) as [g [G W]]. exists g.
      split;[exact G|]. unfold key. rewrite B,(Snapshot.key_same _ _ A). exact W.
  Qed.
  Definition replace {H:Type} (st:store_record H) k g v :=
    let g':=Build_global (g_mut g) v in
    Build_store_record (s_funcs st) (s_tables st) (s_mems st) (seq.set_nth g' (s_globals st) k g').
  Lemma global_update {H} snap s (st:store_record H) inst j k g v :
    globals snap st inst ->
    nth_error (inst_globs inst) j=Some k ->
    nth_error (s_globals st) k=Some g ->
    globals (V.updated true s snap (N.of_nat j) v) (replace st k g v) inst.
  Proof.
    intros [U F] K E.
    change (globals (Snapshot.put snap 5 (key snap j) (Linear.raw v)) (replace st k g v) inst).
    assert (Y:forall n,key (Snapshot.put snap 5 (key snap j) (Linear.raw v)) n=key snap n)
      by reflexivity.
    split;[intros l r a b L R;rewrite !Y;exact (U _ _ _ _ L R)|].
    intros i p P0. unfold replace. cbn [s_globals]. setoid_rewrite Y.
    destruct (lookup_set _ _ (Build_global (g_mut g) v) (present _ _ _ E)) as [L Z].
    rewrite Z. destruct (Nat.eqb_spec p k).
    - subst p. rewrite (proj2 (U _ _ _ _ P0 K) eq_refl).
      eexists. split;[reflexivity|apply Snapshot.written].
    - destruct (F _ _ P0) as [x [A G]]. exists x. split;[exact A|].
      rewrite Snapshot.distinct;[exact G|right]. intro A0.
      apply (proj1 (U _ _ _ _ K P0)) in A0. congruence.
  Qed.
  Section Instructions.
    Context {hf:eqtype.Equality.type} (h:host hf) (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame).
    Lemma outer snap s anchor base j :
      locals snap s anchor f -> anchor<=base -> indexed (f_locs f) j -> V.place false s (N.of_nat j) base.
    Proof. intros L B J. destruct (place _ _ _ _ _ L J);unfold V.place;auto;right;lia. Qed.
    Theorem get_local rom mut snap s a anchor base vs j v b c :
      at_pc rom snap s a base vs -> Reader.byte a=Some (32,b) ->
      Reader.u32 b=Some (N.of_nat j,c) -> locals snap s anchor f -> anchor<=base ->
      nth_error (f_locs f) j=Some v ->
      step h hs st f [AI_basic (BI_get_local j)] st f [const v] /\
      exists es,LebRun.stream b c es /\ P.retire rom mut snap s base vs (Prefix.cost es+14) c v.
    Proof.
      intros Q E X L D K. split;[now apply r_get_local|].
      exact (V.get _ _ _ _ _ _ _ false _ _ _ _ Q E X (outer _ _ _ _ _ L D (present _ _ _ K))
        (proj2 L _ _ K)).
    Qed.
    Theorem assign_local rom mut snap s a anchor base vs tee j v b c :
      at_pc rom snap s a base (v::vs) -> Reader.byte a=Some (V.set_op false tee,b) ->
      Reader.u32 b=Some (N.of_nat j,c) -> locals snap s anchor f -> anchor<=base -> indexed (f_locs f) j ->
      effects h hs st f tee j v /\
      exists es t,LebRun.stream b c es /\
        path rom mut snap s (Prefix.cost es+14+14) (V.updated false s snap (N.of_nat j) v) t /\
        at_pc rom (V.updated false s snap (N.of_nat j) v) t c base (V.kept tee v vs) /\
        Pop.context s t /\ locals (V.updated false s snap (N.of_nat j) v) t anchor (changed f j v).
    Proof.
      intros Q E X L D K. split;[now apply set_or_tee|].
      destruct (V.assign _ mut _ _ _ _ _ false tee _ _ _ _ Q E X
        (outer _ _ _ _ _ L D K) ltac:(discriminate)) as [es [A [t [B0 [T C0]]]]].
      exists es,t. split;[exact A|]. split;[exact B0|]. split;[exact T|].
      split;[exact C0|]. exact (saved _ _ _ _ _ _ _ L K C0).
    Qed.

    Theorem get_global rom mut snap s a base vs j k b c :
      at_pc rom snap s a base vs -> Reader.byte a=Some (35,b) ->
      Reader.u32 b=Some (N.of_nat j,c) -> globals snap st (f_inst f) ->
      nth_error (inst_globs (f_inst f)) j=Some k ->
      exists es v,(exists g,nth_error (s_globals st) k=Some g /\ v=g_val g) /\
        step h hs st f [AI_basic (BI_get_global j)] st f [const v] /\
        LebRun.stream b c es /\ P.retire rom mut snap s base vs (Prefix.cost es+14) c v.
    Proof.
      intros Q E X [_ F] K. destruct (F _ _ K) as [g [A B0]].
      destruct (V.get _ mut _ _ _ _ _ true _ (g_val g) _ _ Q E X (or_introl eq_refl) B0)
        as [es [Z G]].
      exists es,(g_val g). split;[now exists g|]. split;[|auto]. apply r_get_global.
      unfold sglob_val,sglob,sglob_ind. rewrite K. cbn [option_bind]. now rewrite A.
    Qed.
    Theorem set_global rom mut snap s a base vs j k v b c :
      at_pc rom snap s a base (v::vs) -> Reader.byte a=Some (36,b) ->
      Reader.u32 b=Some (N.of_nat j,c) -> globals snap st (f_inst f) ->
      nth_error (inst_globs (f_inst f)) j=Some k ->
      In (N.of_nat j) mut ->
      exists es st',(exists g,nth_error (s_globals st) k=Some g /\ st'=replace st k g v) /\
        step h hs st f [const v;AI_basic (BI_set_global j)] st' f [] /\
        LebRun.stream b c es /\
        V.post rom mut snap s base vs (Prefix.cost es+14+14) c true false (N.of_nat j) v /\
        globals (V.updated true s snap (N.of_nat j) v) st' (f_inst f) /\
        s_mems st'=s_mems st /\ s_funcs st'=s_funcs st /\ s_tables st'=s_tables st.
    Proof.
      intros Q E X F K M. destruct (proj2 F _ _ K) as [g [A B0]].
      destruct (V.assign _ mut _ _ _ _ _ true false _ _ _ _ Q E X
        (or_introl eq_refl) (fun _=>conj eq_refl M)) as [es [G H]].
      exists es,(replace st k g v). split;[now exists g|]. split.
      - apply r_set_global. unfold supdate_glob,sglob_ind. rewrite K. cbn [option_bind].
        unfold supdate_glob_s. now rewrite A.
      - split;[exact G|]. split;[exact H|]. split;[|repeat split;reflexivity].
        exact (global_update _ _ _ _ _ _ _ _ F K A).
    Qed.
  End Instructions.
End Variables.
