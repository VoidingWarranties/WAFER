(* SPDX-License-Identifier: Apache-2.0 *)
(* IDs index a duplicate-free dictionary of full Wasm function types.
   Repeated module type entries need not have the same type index. *)
From WAFER Require Export TableClock.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine Retire BranchPrefix CallPrefix.
Module Signatures.
  Local Open Scope N_scope.
  Local Opaque step Clock.next.
  Definition key (dict:list function_type) i ty :=
    i<2^32 /\ nth_error dict (N.to_nat i)=Some ty.
  Theorem agree dict i j a b :
    NoDup dict -> key dict i a -> key dict j b -> (i=j <-> a=b).
  Proof.
    intros U [_ X] [_ Y0]. split;[congruence|]. intro E.
    apply N2Nat.inj. apply (proj1 (NoDup_nth_error dict) U).
    - apply nth_error_Some. now rewrite X.
    - congruence.
  Qed.
  Lemma selector_nat n : N.to_nat (selector n)=Wasm_int.nat_of_uint i32m n.
  Proof. exact (Z_N_nat (WasmWord.W32.unsigned n)). Qed.
  Definition types snap dict inst :=
    forall j ty,nth_error (inst_types inst) j=Some ty ->
    exists k,key dict k ty /\ Snapshot.get snap 7 (N.of_nat j)=Some k.
  Section Store.
    Context {hf:eqtype.Equality.type} (st:store_record (eqtype.Equality.sort hf)) (f:frame).
    Definition points snap dict i (el:funcelem) :=
      match el with
      | None=>exists k,k<2^32 /\ Snapshot.get snap 8 i=Some (R.pair R.null k)
      | Some a=>exists fn tag cl,
          fn<R.null /\ nth_error (inst_funcs (f_inst f)) (N.to_nat fn)=Some a /\
          nth_error (s_funcs st) a=Some cl /\ key dict tag (@cl_type hf cl) /\
          Snapshot.get snap 8 i=Some (R.pair fn tag)
      end.
    Record table snap dict tab : Prop := {
      address:exists p tl,inst_tab (f_inst f)=p::tl /\ nth_error (s_tables st) p=Some tab;
      slots:forall j el,nth_error (table_data tab) j=Some el ->
        points snap dict (N.of_nat j) el;
      size:mailbox snap (N.of_nat (length (table_data tab)))
    }.
    Lemma index snap dict tab i :
      table snap dict tab -> @stab_addr hf st f i=
        match nth_error (table_data tab) i with Some x=>x|_=>None end.
    Proof.
      intros [[p [tl [X Y0]]] _ _]. unfold stab_addr,stab_index.
      rewrite X,Y0. cbn [option_bind]. now destruct (nth_error (table_data tab) i).
    Qed.
  End Store.

  Section Semantics.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h))
      (st:store_record (eqtype.Equality.sort hf)) (f:frame).
    Definition step ins out := @reduce hf h hs st f ins hs st f out.
    Definition code n j := [MemoryStep.const (VAL_int32 n);AI_basic (BI_call_indirect j)].
    Theorem call_direct rom mut snap s a base vs j addr b c :
      at_pc rom snap s a base vs -> Reader.byte a=Some (16,b) ->
      Reader.u32 b=Some (N.of_nat j,c) -> nth_error (inst_funcs (f_inst f)) j=Some addr ->
      step [AI_basic (BI_call j)] [AI_invoke addr] /\
      exists es t,LebRun.stream b c es /\
        P.pending rom mut snap s base vs (Prefix.cost es+1) t c Call /\ t Aux=N.of_nat j.
    Proof. intros A E X H. split;[now apply r_call|exact (CallPrefix.direct _ _ _ _ _ _ _ _ _ _ A E X)]. Qed.

    Definition decision rom mut snap s base vs m d n j :=
      (step (code n j) [AI_trap] /\
        (trapped rom mut snap s (m+1) 6 \/
         trapped rom mut snap s (m+14+1) 6 \/
         trapped rom mut snap s (m+14+14+1) 7)) \/
      (exists t addr,step (code n j) [AI_invoke addr] /\
        P.pending rom mut snap s base vs (m+14+14+1) t d Call /\
        nth_error (inst_funcs (f_inst f)) (N.to_nat (t Aux))=Some addr /\
        exists cl,nth_error (s_funcs st) addr=Some cl /\
          nth_error (inst_types (f_inst f)) j=Some (@cl_type hf cl)).

    Theorem call_indirect rom mut snap s a base vs n j b c d dict tab ty :
      at_pc rom snap s a base (VAL_int32 n::vs) ->
      Reader.byte a=Some (17,b) -> Reader.u32 b=Some (N.of_nat j,c) -> Reader.byte c=Some (0,d) ->
      @table hf st f snap dict tab -> types snap dict (f_inst f) -> NoDup dict ->
      nth_error (inst_types (f_inst f)) j=Some ty ->
      exists es,LebRun.stream b c es /\ decision rom mut snap s base vs (size_cost es) d n j.
    Proof.
      intros A E X D T U V Y0.
      destruct (indirect rom mut snap _ _ _ _ _ _ _ _ _ _ A E X D (size _ _ _ _ _ T))
        as [es [u [S [Q [K [B0 H]]]]]].
      exists es. split;[exact S|]. pose proof (TableClock.index _ _ _ _ _ _ _ _ _ _ _ Q K B0) as J.
      pose proof (index _ _ _ _ _ (Wasm_int.nat_of_uint i32m n) T) as Z.
      rewrite <-selector_nat in Z.
      destruct (N.ltb_spec (selector n) (N.of_nat (length (table_data tab)))) as [L|L].
      2: { left. split;[|now left].
        assert (M0:nth_error (table_data tab) (N.to_nat (selector n))=None) by (apply nth_error_None;lia).
        rewrite M0,selector_nat in Z. apply r_call_indirect_failure2;exact Z. }
      destruct (nth_error (table_data tab) (N.to_nat (selector n))) as [el|] eqn:P0.
      2: { apply nth_error_None in P0. lia. }
      rewrite selector_nat in Z.
      pose proof (slots _ _ _ _ _ T _ _ P0) as F. rewrite N2Nat.id in F.
      destruct el as [addr|].
      2: { destruct F as [tag [M0 I]].
        destruct (J _ (conj I (R.cap R.null tag eq_refl M0))) as [v [W [G _]]].
        pose proof (TableClock.lookup _ _ _ _ _ _ _ _ _ _ _ W G eq_refl M0) as A0.
        left. split;[apply r_call_indirect_failure2;exact Z|right;now left]. }
      destruct F as [fn [tag [cl [M0 [I [C0 [G W]]]]]]].
      assert (F0:fn<2^32) by (unfold R.null in M0;lia).
      destruct (J _ (conj W (R.cap _ _ F0 (proj1 G)))) as [v [Q0 [G0 H0]]].
      pose proof (TableClock.lookup _ _ _ _ _ _ _ _ _ _ _ Q0 G0 F0 (proj1 G)) as B1.
      rewrite (proj2 (N.eqb_neq fn R.null) ltac:(lia)) in B1.
      destruct (U _ _ Y0) as [req [G1 P1]]. rewrite H0,H in B1.
      specialize (B1 req (conj P1 (proj1 G1))). unfold TableClock.checked in B1.
      pose proof (agree _ _ _ _ _ V G G1) as EQ.
      destruct (N.eqb_spec tag req) as [Y1|Y1].
      - destruct B1 as [t [O0 N]]. right. exists t,addr. split.
        + apply r_call_indirect_success with cl;[exact Z|exact C0|].
          unfold stypes. now rewrite Y0,(proj1 EQ Y1).
        + split;[exact O0|]. split;[now rewrite N|]. exists cl. split;[exact C0|now rewrite (proj1 EQ Y1)].
      - left. split;[|right;now right].
        apply r_call_indirect_failure1 with addr cl;[exact Z|exact C0|].
        unfold stypes. rewrite Y0. intro BAD. inversion BAD;subst. tauto.
    Qed.
  End Semantics.
End Signatures.
