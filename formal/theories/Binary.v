(* SPDX-License-Identifier: Apache-2.0 *)
(* Core 1.0 modules. Standard sections occur in order at most once,
   omitted vectors are empty, custom payloads never enter the AST.
   Keep locations separately from the WasmCert syntax tree. *)
From Sable Require Export Sections.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import World Reader Consumption.
Module Binary.
  Local Open Scope N_scope.
  Module D:=Declarations.
  Module S0:=Sections.
  Record file := File {
    types:list (N*function_type);
    imports:list module_import;
    functions:list nat;
    tables:list module_table;
    memories:list memory_type;
    globals:list module_glob;
    exports:list (N*module_export);
    start:option module_start;
    elements:list module_element;
    bodies:list D.function;
    data:list (N*module_data)
  }.
  Definition ast m := Build_module (map snd (types m))
    (map D.declaration (combine (functions m) (bodies m))) (tables m) (memories m)
    (globals m) (elements m) (map snd (data m)) (start m) (imports m) (map snd (exports m)).
  Definition maps m:=D.maps (bodies m).
  Definition preamble:list N:=[0;97;115;109;1;0;0;0].
  Definition magic := let! xs:=many 8 byte in
    if list_eq_dec N.eq_dec xs preamble then ret tt else Reader.fail.
  Definition parse :=
    let! _:=magic in
    let! types:=S0.take 1 (vector32 D.signature) [] in
    let! imports:=S0.take 2 (vector32 D.imported) [] in
    let! functions:=S0.take 3 (vector32 idx) [] in
    let! tables:=S0.take 4 (vector32 D.tab) [] in
    let! memories:=S0.take 5 (vector32 D.limits) [] in
    let! globals:=S0.take 6 (vector32 D.global) [] in
    let! exports:=S0.take 7 (vector32 D.exported) [] in
    let! start:=S0.take 8 D.start None in
    let! elements:=S0.take 9 (vector32 D.elem) [] in
    let! bodies:=S0.take 10 (vector32 (sized D.body)) [] in
    let! data:=S0.take 11 (vector32 D.data) [] in
    let! _:=S0.gap in
    let! _:=check (Nat.eqb (length functions) (length bodies)) in
    ret (File types imports functions tables memories globals exports start elements bodies data).
  Inductive module_bytes : cursor -> file -> cursor -> Prop :=
    | grammar a b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 z
        types imports functions tables memories globals exports start elements bodies data :
      many 8 byte a=Some (preamble,b0) ->
      S0.item 1 (vector32 D.signature) [] b0 types b1 ->
      S0.item 2 (vector32 D.imported) [] b1 imports b2 ->
      S0.item 3 (vector32 idx) [] b2 functions b3 ->
      S0.item 4 (vector32 D.tab) [] b3 tables b4 ->
      S0.item 5 (vector32 D.limits) [] b4 memories b5 ->
      S0.item 6 (vector32 D.global) [] b5 globals b6 ->
      S0.item 7 (vector32 D.exported) [] b6 exports b7 ->
      S0.item 8 D.start None b7 start b8 ->
      S0.item 9 (vector32 D.elem) [] b8 elements b9 ->
      S0.item 10 (vector32 (sized D.body)) [] b9 bodies b10 ->
      S0.item 11 (vector32 D.data) [] b10 data b11 ->
      S0.padding b11 z -> length functions=length bodies ->
      module_bytes a (File types imports functions tables memories globals exports start elements bodies data) z.
  Lemma magic_ok : advances magic.
  Proof.
    apply bind_ok;[apply many_ok,byte_ok|].
    intro xs. destruct (list_eq_dec _ _ _);[apply ret_ok|apply fail_ok].
  Qed.
  Lemma preamble_spec a b : magic a=Some (tt,b) <-> many 8 byte a=Some (preamble,b).
  Proof.
    unfold magic. rewrite then_read. split.
    - intros [xs [c [E K]]]. destruct (list_eq_dec _ _ _);[inversion K;subst;exact E|discriminate].
    - intro E. exists preamble,b. destruct (list_eq_dec N.eq_dec preamble preamble);[now split|contradiction].
  Qed.
  Lemma advances : Reader.advances parse.
  Proof.
    apply bind_ok;[apply magic_ok|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.signature_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.imported_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ idx_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.tab_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.limits_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.global_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.exported_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ D.start_ok)|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.elem_ok))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ (sized_ok _ D.body_ok)))|]. intro.
    apply bind_ok;[exact (S0.take_ok _ _ _ (vector_ok _ D.data_ok))|]. intro.
    apply bind_ok;[apply S0.gap_ok|]. intro. apply bind_ok;[apply check_ok|intro;apply ret_ok].
  Qed.
  Theorem sound a m z : parse a=Some (m,z) -> module_bytes a m z.
  Proof.
    intro E. apply then_read in E as [[] [b0 [H E]]]. apply preamble_spec in H.
    apply then_read in E as [m_types [b1 [H1 E]]]. apply S0.field in H1.
    apply then_read in E as [m_imports [b2 [H2 E]]]. apply S0.field in H2.
    apply then_read in E as [m_functions [b3 [H3 E]]]. apply S0.field in H3.
    apply then_read in E as [m_tables [b4 [H4 E]]]. apply S0.field in H4.
    apply then_read in E as [m_memories [b5 [H5 E]]]. apply S0.field in H5.
    apply then_read in E as [m_globals [b6 [H6 E]]]. apply S0.field in H6.
    apply then_read in E as [m_exports [b7 [H7 E]]]. apply S0.field in H7.
    apply then_read in E as [m_start [b8 [H8 E]]]. apply S0.field in H8.
    apply then_read in E as [m_elements [b9 [H9 E]]]. apply S0.field in H9.
    apply then_read in E as [m_bodies [b10 [H10 E]]]. apply S0.field in H10.
    apply then_read in E as [m_data [b11 [H11 E]]]. apply S0.field in H11.
    apply then_read in E as [[] [u [P E]]]. apply S0.skips in P.
    apply then_read in E as [[] [v [V K]]]. unfold check in V.
    destruct (Nat.eqb_spec (length m_functions) (length m_bodies));[|discriminate].
    inversion V;subst v. inversion K;subst m u. econstructor;eassumption.
  Qed.
  Theorem complete a m z : module_bytes a m z -> parse a=Some (m,z).
  Proof.
    intro H. destruct H as [a b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 z
      m_types m_imports m_functions m_tables m_memories m_globals m_exports m_start m_elements m_bodies m_data
      X K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 P L].
    apply then_read. exists tt,b0. split;[now apply preamble_spec|].
    apply then_read. exists m_types,b1. split;[now apply S0.field|].
    apply then_read. exists m_imports,b2. split;[now apply S0.field|].
    apply then_read. exists m_functions,b3. split;[now apply S0.field|].
    apply then_read. exists m_tables,b4. split;[now apply S0.field|].
    apply then_read. exists m_memories,b5. split;[now apply S0.field|].
    apply then_read. exists m_globals,b6. split;[now apply S0.field|].
    apply then_read. exists m_exports,b7. split;[now apply S0.field|].
    apply then_read. exists m_start,b8. split;[now apply S0.field|].
    apply then_read. exists m_elements,b9. split;[now apply S0.field|].
    apply then_read. exists m_bodies,b10. split;[now apply S0.field|].
    apply then_read. exists m_data,b11. split;[now apply S0.field|].
    apply then_read. exists tt,z. split;[now apply S0.skips|].
    unfold check. now rewrite L,Nat.eqb_refl.
  Qed.
  Definition source xs m := module_bytes (at_byte 0 xs) m (at_byte (D.len xs) []).
  Definition decode := run parse.
  Theorem exact xs m : decode xs=Some m <-> source xs m.
  Proof.
    split;[intro E;apply sound;exact (consumed _ _ _ advances E)|].
    intro E. apply complete in E. unfold decode,run. now rewrite E.
  Qed.
  Lemma field_valid {A} rom tag (p:read A) def a x z :
    CodePort.valid rom a -> Reader.advances p ->
    S0.item tag p def a x z -> CodePort.valid rom z.
  Proof.
    intros V P E. apply S0.field in E. exact (after _ _ _ V (S0.take_ok _ _ _ P _ _ _ E)).
  Qed.
  Lemma placed rom a fs z :
    CodePort.valid rom a -> S0.item 10 (vector32 (sized D.body)) [] a fs z ->
    Forall (D.placed rom) fs /\ NoDup (D.keys fs).
  Proof.
    intros V [b [P [[_ [-> _]]|E]]];[split;constructor|].
    apply S0.skips in P. pose proof (after _ _ _ V (S0.gap_ok _ _ _ P)) as W.
    apply then_read in E as [[] [c [X K]]].
    apply measured in K as [n [d [L [U _]]]]. apply vector_spec in U as [e [Y G]].
    pose proof (after _ _ _ W (expect_ok _ _ _ _ X)) as C.
    pose proof (after _ _ _ C (unsigned _ _ _ L)) as D0.
    destruct (D.placements _ _ _ _ (after _ _ _ D0 (unsigned _ _ _ Y)) G)
      as [B0 [N0 _]]. auto.
  Qed.
  Theorem layout rom m : D.len rom<2^32 -> source rom m ->
    length (functions m)=length (bodies m) /\
    Forall (D.placed rom) (bodies m) /\ NoDup (map Blocks.key (maps m)).
  Proof.
    intros L0 E. unfold source in E.
    remember (at_byte 0 rom) as a. remember (at_byte (D.len rom) []) as z.
    destruct E as [a b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 z
      m_types m_imports m_functions m_tables m_memories m_globals m_exports m_start m_elements m_bodies m_data
      X K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 P L].
    split;[exact L|]. subst a.
    pose proof (after _ _ _ (Consumption.source rom L0) (many_ok _ _ byte_ok _ _ _ X)) as V0.
    pose proof (field_valid _ _ _ _ _ _ _ V0 (vector_ok _ D.signature_ok) K1) as V1.
    pose proof (field_valid _ _ _ _ _ _ _ V1 (vector_ok _ D.imported_ok) K2) as V2.
    pose proof (field_valid _ _ _ _ _ _ _ V2 (vector_ok _ idx_ok) K3) as V3.
    pose proof (field_valid _ _ _ _ _ _ _ V3 (vector_ok _ D.tab_ok) K4) as V4.
    pose proof (field_valid _ _ _ _ _ _ _ V4 (vector_ok _ D.limits_ok) K5) as V5.
    pose proof (field_valid _ _ _ _ _ _ _ V5 (vector_ok _ D.global_ok) K6) as V6.
    pose proof (field_valid _ _ _ _ _ _ _ V6 (vector_ok _ D.exported_ok) K7) as V7.
    pose proof (field_valid _ _ _ _ _ _ _ V7 D.start_ok K8) as V8.
    pose proof (field_valid _ _ _ _ _ _ _ V8 (vector_ok _ D.elem_ok) K9) as V9.
    exact (placed _ _ _ _ V9 K10).
  Qed.
End Binary.
