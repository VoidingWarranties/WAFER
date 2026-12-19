(* SPDX-License-Identifier: Apache-2.0 *)
(* Core 1.0 declaration productions. Preserve source offsets needed
   by the type, export and data journal records. Check the aggregate
   local count in binary, before expanding any repetition. *)
From Sable Require Export Expression Utf8 LebGrammar.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import World Reader Consumption.
Module Declarations.
  Local Open Scope N_scope.
  Definition option_read {A} (o:option A) : read A :=
    match o with Some x=>ret x|None=>Reader.fail end.
  Definition valtype : read value_type :=
    let! x:=byte in match Expression.blocktype x with
      Some (Some t)=>ret t|_=>Reader.fail end.
  Definition len {A} (xs:list A) := N.of_nat (length xs).
  Definition located {A} (p:read (list A)) :=
    let! xs:=p in let! high:=here in ret (high-len xs,xs).
  Definition signature :=
    let! _:=expect 96 in let! params0:=located (vector32 valtype) in
    let! rs:=vector32 valtype in ret (fst params0,Tf (snd params0) rs).
  Definition flag : read bool :=
    let! x:=byte in if x=?0 then ret false else if x=?1 then ret true else Reader.fail.
  Definition limits :=
    let! bounded:=flag in let! lo:=u32 in
    if bounded then let! hi:=u32 in ret (Build_limits lo (Some hi))
    else ret (Build_limits lo None).
  Definition table :=
    let! _:=expect 112 in let! l:=limits in ret (Build_table_type l ELT_funcref).
  Definition tab := let! t:=table in ret (Build_module_table t).
  Definition globaltype :=
    let! ty:=valtype in let! m:=flag in ret (Build_global_type (if m then MUT_mut else MUT_immut) ty).
  Definition descriptor k : read import_desc :=
    if k=?0 then let! i:=idx in ret (ID_func i) else
    if k=?1 then let! t:=table in ret (ID_table t) else
    if k=?2 then let! t:=limits in ret (ID_mem t) else
    if k=?3 then let! t:=globaltype in ret (ID_global t) else Reader.fail.
  Definition imported :=
    let! m:=Utf8.name in let! n:=Utf8.name in
    let! k:=byte in let! d:=descriptor k in ret (Build_module_import m n d).
  Definition global :=
    let! g:=globaltype in let! es:=Expression.expr in ret (Build_module_glob g (fst es)).
  Definition export_at k i :=
    if k=?0 then Some (MED_func (Mk_funcidx i)) else
    if k=?1 then Some (MED_table (Mk_tableidx i)) else
    if k=?2 then Some (MED_mem (Mk_memidx i)) else
    if k=?3 then Some (MED_global (Mk_globalidx i)) else None.
  Definition exported :=
    let! n:=located Utf8.name in let! k:=byte in let! i:=idx in
    let! d:=option_read (export_at k i) in ret (fst n,Build_module_export (snd n) d).
  Definition start := let! i:=idx in ret (Some (Build_module_start (Mk_funcidx i))).
  Definition elem :=
    let! t:=idx in let! off:=Expression.expr in let! fs:=vector32 idx in
    ret (Build_module_element (Mk_tableidx t) (fst off) (map Mk_funcidx fs)).
  Definition data :=
    let! m:=idx in let! off:=Expression.expr in let! blob:=located Utf8.blob in
    ret (fst blob,Build_module_data (Mk_memidx m) (fst off) (snd blob)).
  Definition group := let! n:=u32 in let! t:=valtype in ret (n,t).
  Definition groups := list (N*value_type).
  Fixpoint total (xs:groups) := match xs with []=>0|(n,_)::ys=>n+total ys end.
  Definition expand (xs:groups) := flat_map (fun '(n,t)=>repeat t (N.to_nat n)) xs.
  Record function := Function {locals:groups;entry:N;code:Expression.code}.
  Definition body :=
    let! ls:=vector32 group in let! _:=check (total ls<?2^32) in let! a:=here in
    let! es:=Expression.expr in ret (Function ls a es).
  Definition declaration (params0:nat*function) :=
    let f:=snd params0 in Build_module_func (Mk_typeidx (fst params0)) (expand (locals f)) (fst (code f)).
  Lemma local_count xs : len (expand xs)=total xs.
  Proof.
    induction xs as [|[n t] xs IH];[reflexivity|].
    unfold len,expand in *. cbn [flat_map total]. rewrite app_length,repeat_length,Nat2N.inj_add,N2Nat.id,IH.
    reflexivity.
  Qed.

  Lemma option_ok {A} (x:option A) : advances (option_read x).
  Proof. destruct x;[apply ret_ok|apply fail_ok]. Qed.
  Lemma valtype_ok : advances valtype.
  Proof.
    apply bind_ok;[apply byte_ok|]. intro x. destruct (Expression.blocktype x) as [[t|]|];
      [apply ret_ok|apply fail_ok|apply fail_ok].
  Qed.
  Lemma flag_ok : advances flag.
  Proof.
    apply bind_ok;[apply byte_ok|]. intro x. destruct (x=?0),(x=?1);try apply ret_ok;apply fail_ok.
  Qed.
  Lemma located_ok {A} (p:read (list A)) : advances p -> advances (located p).
  Proof.
    intro E. apply bind_ok;[exact E|]. intro xs. apply bind_ok;[apply here_ok|intro;apply ret_ok].
  Qed.
  Ltac readers :=
    repeat first [apply ret_ok|apply fail_ok|apply check_ok|apply option_ok|apply expect_ok|
      apply valtype_ok|apply byte_ok|apply idx_ok|apply unsigned|apply flag_ok|apply Utf8.name_ok|
      apply Utf8.octet_ok|apply Expression.advances|apply here_ok|apply located_ok|
      apply vector_ok|apply bind_ok|match goal with |- forall _, advances _ => intro end].
  Lemma signature_ok : advances signature.
  Proof. unfold signature. readers. Qed.
  Lemma limits_ok : advances limits.
  Proof. apply bind_ok;[exact flag_ok|]. intros [];readers. Qed.
  Lemma table_ok : advances table.
  Proof. apply bind_ok;[apply expect_ok|]. intro. apply bind_ok;[exact limits_ok|intro;apply ret_ok]. Qed.
  Lemma tab_ok : advances tab.
  Proof. apply bind_ok;[exact table_ok|intro;apply ret_ok]. Qed.
  Lemma globaltype_ok : advances globaltype.
  Proof. unfold globaltype. readers. Qed.
  Lemma descriptor_ok k : advances (descriptor k).
  Proof.
    unfold descriptor. repeat match goal with |- context [if ?b then _ else _]=>destruct b end.
    - apply bind_ok;[apply idx_ok|intro;apply ret_ok].
    - apply bind_ok;[apply table_ok|intro;apply ret_ok].
    - apply bind_ok;[apply limits_ok|intro;apply ret_ok].
    - apply bind_ok;[apply globaltype_ok|intro;apply ret_ok].
    - apply fail_ok.
  Qed.
  Lemma imported_ok : advances imported.
  Proof.
    apply bind_ok;[apply Utf8.name_ok|]. intro. apply bind_ok;[apply Utf8.name_ok|].
    intro. apply bind_ok;[apply byte_ok|]. intro. apply bind_ok;[apply descriptor_ok|intro;apply ret_ok].
  Qed.
  Lemma global_ok : advances global.
  Proof. apply bind_ok;[apply globaltype_ok|]. intro. apply bind_ok;[apply Expression.advances|intro;apply ret_ok]. Qed.
  Lemma exported_ok : advances exported.
  Proof. unfold exported. readers. Qed.
  Lemma start_ok : advances start.
  Proof. unfold start. readers. Qed.
  Lemma elem_ok : advances elem.
  Proof. unfold elem. readers. Qed.
  Lemma data_ok : advances data.
  Proof. unfold data,Utf8.blob. readers. Qed.
  Lemma group_ok : advances group.
  Proof. unfold group. readers. Qed.
  Lemma body_ok : advances body.
  Proof. apply bind_ok;[apply vector_ok,group_ok|]. intro. readers. Qed.

  Definition placed rom f := exists a z,
    CodePort.valid rom a /\ pc a=entry f /\ pc a<>0 /\
    Blocks.body a (fst (code f)) (snd (code f)) z /\ Zones.end_at z /\
    total (locals f)<2^32.
  Definition maps fs:=flat_map (fun f=>snd (code f)) fs.
  Definition keys fs:=map Blocks.key (maps fs).
  Definition interval u v i:=pc u<=i<pc v.
  Theorem placement rom u f v :
    CodePort.valid rom u -> sized body u=Some (f,v) ->
    placed rom f /\ NoDup (keys [f]) /\ Forall (interval u v) (keys [f]).
  Proof.
    intros V Y. apply measured in Y as [n [b [K [E L]]]].
    pose proof (after _ _ _ V (unsigned _ _ _ K)) as V0.
    pose proof (unsigned_step _ _ _ K) as [G _].
    apply then_read in E as [ls [c [R T]]].
    apply then_read in T as [[] [d [A T]]].
    unfold check in A. destruct (total ls<?2^32) eqn:P0;[|discriminate].
    apply N.ltb_lt in P0. inversion A;subst d.
    apply then_read in T as [start0 [x [X T]]]. inversion X;subst start0 x.
    apply then_read in T as [[es bs] [y [S0 T]]]. inversion T;subst y f.
    apply Expression.decoded in S0 as [z [B0 F]].
    pose proof (vector_ok _ group_ok _ _ _ R) as H. pose proof (proj1 (sizes _ _ H)).
    split.
    - exists c,z. split;[exact (after _ _ _ V0 H)|]. split;[reflexivity|]. split;[lia|].
      split;[exact B0|]. split;[now exists v|exact P0].
    - unfold keys,maps. cbn [flat_map code snd]. rewrite app_nil_r. split.
      + exact (Blocks.distinct _ _ _ _ B0).
      + apply Forall_forall. intros i M. pose proof (Blocks.bounds _ _ _ _ _ B0 M).
        pose proof (Zones.distance _ _ _ F). unfold interval. lia.
  Qed.
  Theorem placements rom u fs v :
    CodePort.valid rom u -> many (length fs) (sized body) u=Some (fs,v) ->
    Forall (placed rom) fs /\ NoDup (keys fs) /\ Forall (interval u v) (keys fs).
  Proof.
    revert u. induction fs as [|f fs IH];intros u V E;[repeat split;constructor|].
    apply then_read in E as [g [b [G R]]]. apply then_read in R as [gs [c [D T]]].
    inversion T;subst g gs c. destruct (placement _ _ _ _ V G) as [P [Q U]].
    pose proof (sized_ok _ body_ok _ _ _ G) as H.
    destruct (IH _ (after _ _ _ V H) D) as [P' [Q' U']].
    split;[now constructor|]. replace (keys (f::fs)) with (keys [f]++keys fs).
    2: { unfold keys,maps. cbn [flat_map]. now rewrite app_nil_r,map_app. }
    split.
    - apply Blocks.join;[exact Q|exact Q'|]. intros i K L.
      apply (proj1 (Forall_forall _ _) U) in K. apply (proj1 (Forall_forall _ _) U') in L.
      unfold interval in *. lia.
    - pose proof (sizes _ _ H).
      pose proof (sizes _ _ (many_ok _ _ (sized_ok _ body_ok) _ _ _ D)).
      apply Forall_app. split;[eapply Forall_impl;[|exact U]|eapply Forall_impl;[|exact U']];
        unfold interval;intros;lia.
  Qed.
End Declarations.
