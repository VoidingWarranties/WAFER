(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolve the actual caller's name bytes and raw scalar arguments.
   Float and integer arguments travel as unmodified bit patterns. *)
From WAFER Require Export RamGuest RamRead.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module Entry.
  Local Open Scope N_scope.
  Fixpoint arguments ts xs:option (list value):=
    match ts,xs with
    | [],[]=>Some []
    | t::ts,x::xs=>
      let a:=CatalogBytes.scalar t x in
      if Linear.raw a=?x then option_map (cons a) (arguments ts xs) else None
    | _,_=>None end.
  Lemma args ts xs vs:arguments ts xs=Some vs ->
    map typeof vs=ts /\ map Linear.raw vs=xs.
  Proof.
    revert xs vs. induction ts as [|t ts IH];intros [|x xs] vs H;try discriminate.
    - injection H as <-. now split.
    - cbn [arguments] in H. destruct (N.eqb_spec (Linear.raw (CatalogBytes.scalar t x)) x) as [E|E];[|discriminate].
      destruct (arguments ts xs) as [ys|] eqn:A;[|discriminate]. injection H as <-.
      destruct (IH _ _ A) as [T W]. cbn [map]. rewrite T,W,E. now destruct t.
  Qed.
  Definition named (k:name) j ps rs vs:=
    match arguments ps vs,rs with
    | Some xs,[]=>Some (Session.Request (Some k) j xs None)
    | Some xs,[r]=>Some (Session.Request (Some k) j xs (Some r))
    | _,_=>None end.
  Fixpoint lookup (key vals:list N) names types:option Session.request:=
    match names,types with
    | u::ns,t::ts=>
      if Receipt.same key (map Byte.to_N (modexp_name u)) then
        match modexp_desc u,t with
        | MED_func (Mk_funcidx j),ET_func (Tf ps rs)=>named (modexp_name u) j ps rs vals
        | _,_=>None end
      else lookup key vals ns ts
    | _,_=>None end.
  Definition start b:=
    match Binary.start b with
    | None=>None
    | Some (Build_module_start (Mk_funcidx j))=>Some (Session.Request None j [] None) end.
  Definition request b es k vs:=lookup k vs (mod_exports (Binary.ast b)) es.
  Lemma selected key vals names types a:lookup key vals names types=Some a ->
    exists k j,Session.key a=Some k /\ map Byte.to_N k=key /\ map Linear.raw (Session.args a)=vals /\
      nth_error names j=Some (Build_module_export k (Exports.func (Session.index a))) /\
      nth_error types j=Some (ET_func (Tf (map typeof (Session.args a)) (sigs (Session.result a)))).
  Proof.
    revert types. induction names as [|[k d] ns IH];intros [|t ts] H;try discriminate.
    cbn [lookup modexp_name modexp_desc] in H.
    destruct (Receipt.same _ _) eqn:E.
    - apply Receipt.equal in E. subst key.
      destruct d as [[j]| | |],t as [[ps rs]| | |];try discriminate.
      unfold named in H. destruct (arguments ps vals) as [xs|] eqn:T;[|discriminate].
      destruct (args _ _ _ T) as [<- R].
      destruct rs as [|r [|r0 rs]];try discriminate;injection H as <-;
        exists k,O;now repeat split.
    - destruct (IH ts H) as [n [j [K [M [T [A B]]]]]].
      exists n,(S j). exact (conj K (conj M (conj T (conj A B)))).
  Qed.
  Theorem begin_at b es a:start b=Some a -> Session.permitted b [] es true a /\ Session.key a=None.
  Proof.
    unfold start. destruct (Binary.start b) as [[[j]]|] eqn:S;[|discriminate].
    intro H. injection H as <-. split;[|reflexivity]. split;[apply Nat.le_0_l|].
    exact (conj S (conj eq_refl eq_refl)).
  Qed.
  Lemma absent b:start b=None <-> mod_start (Binary.ast b)=None.
  Proof.
    change (start b=None <-> Binary.start b=None).
    unfold start. destruct (Binary.start b) as [[[j]]|];split;congruence.
  Qed.
  Theorem authorized b es key vals a first:
    (first=true ->start b=None) -> request b es key vals=Some a ->
    Session.permitted b [] es first a /\
    exists k,Session.key a=Some k /\ map Byte.to_N k=key /\ map Linear.raw (Session.args a)=vals.
  Proof.
    intros S H. destruct (selected _ _ _ _ _ H) as [k [j [K [X [Y [T V]]]]]].
    split;[|exists k;auto]. split;[apply Nat.le_0_l|]. rewrite K.
    assert (E:Exports.exposed (Binary.ast b) es k (Session.index a) (Session.args a) (Session.result a))
      by (exists j;auto).
    destruct first;[|exact E]. exact (conj (proj1 (absent _) (S eq_refl)) E).
  Qed.
  Lemma bytes k n:map Byte.to_N k=map Byte.to_N n -> k=n.
  Proof.
    revert n. induction k as [|b k IH];intros [|a n] H;try discriminate;[reflexivity|].
    injection H as X R. f_equal;[|apply IH;exact R].
    apply (f_equal Byte.of_N) in X. now rewrite !Byte.of_to_N in X;injection X.
  Qed.
  Lemma complete vs:arguments (map typeof vs) (map Linear.raw vs)=Some vs.
  Proof.
    induction vs as [|v vs IH];[reflexivity|].
    assert (E:CatalogBytes.scalar (typeof v) (Linear.raw v)=v).
    { destruct v as [i|i|f|f];unfold Linear.raw;cbn [typeof CatalogBytes.scalar Linear.unsigned].
      - rewrite Z2N.id by apply Wasm_int.Int32.unsigned_range. now rewrite Wasm_int.Int32.repr_unsigned.
      - rewrite Z2N.id by apply Wasm_int.Int64.unsigned_range. now rewrite Wasm_int.Int64.repr_unsigned.
      - rewrite Z2N.id by apply Int.unsigned_range. now rewrite Int.repr_unsigned,Float32.of_to_bits.
      - rewrite Z2N.id by apply Int64.unsigned_range. now rewrite Int64.repr_unsigned,Float.of_to_bits. }
    cbn [map arguments]. now rewrite E,N.eqb_refl,IH.
  Qed.
  Lemma present names types j k idx vs r:NoDup (map modexp_name names) ->
    nth_error names j=Some (Build_module_export k (Exports.func idx)) ->
    nth_error types j=Some (ET_func (Tf (map typeof vs) (sigs r))) ->
    lookup (map Byte.to_N k) (map Linear.raw vs) names types=Some (Session.Request (Some k) idx vs r).
  Proof.
    revert names types. induction j as [|j IH];intros [|[n a] ns] [|t ts] H E T;try discriminate.
    - injection E as -> ->. injection T as ->. cbn [lookup modexp_name modexp_desc].
      rewrite (proj2 (Receipt.equal _ _) eq_refl). unfold Exports.func,named.
      rewrite complete. now destruct r.
    - cbn [lookup modexp_name]. apply NoDup_cons_iff in H as [D J].
      destruct (Receipt.same _ _) eqn:Q;[|exact (IH _ _ J E T)].
      apply Receipt.equal,bytes in Q. subst n. exfalso. apply D.
      exact (in_map modexp_name ns _ (nth_error_In ns j E)).
  Qed.
  Theorem exposed b es k idx vs r:Mvp.typing (Binary.ast b) [] es ->
    Exports.exposed (Binary.ast b) es k idx vs r ->
    request b es (map Byte.to_N k) (map Linear.raw vs)=Some (Session.Request (Some k) idx vs r).
  Proof.
    intros [_ [_ [_ [_ [_ [_ [U _]]]]]]] [j [E T]].
    exact (present _ _ _ _ _ _ _ U E T).
  Qed.
End Entry.
