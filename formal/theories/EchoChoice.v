(* SPDX-License-Identifier: Apache-2.0 *)
(* Select by name, independent of where a function is implemented.
   Session.permitted with lower bound zero checks just the scheduling
   and requested type. The actual environment supplies the signature. *)
From Sable Require Export EchoGuest Entry.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoChoice.
  Local Open Scope N_scope.
  Import HostModule.
  Definition command:=option (list N*list N).
  Definition key (a:Session.request):command:=
    option_map (fun k=>(map Byte.to_N k,map Linear.raw (Session.args a))) (Session.key a).
  Definition mandatory g (first:bool):=if first then Entry.start (file g) else None.
  Definition choose g first (cmd:command):=
    match mandatory g first,cmd with
    | Some a,None=>Some a
    | None,Some (k,vs)=>Entry.request (file g) (exports g) k vs
    | _,_=>None end.
  Definition permits g:=Session.permitted (file g) [] (exports g).
  Lemma optional g first:mandatory g first=None -> first=true -> Binary.start (file g)=None.
  Proof. intros E ->. exact (proj1 (Entry.absent _) E). Qed.
  Lemma allowed g first cmd a:choose g first cmd=Some a -> permits g first a /\ key a=cmd.
  Proof.
    unfold choose. destruct (mandatory g first) as [v|] eqn:E;intros H;
      destruct cmd as [[k vs]|];try discriminate.
    - injection H as ->. destruct first;[|discriminate].
      destruct (Entry.begin_at _ (exports g) _ E) as [K X].
      split;[exact K|]. unfold key. now rewrite X.
    - destruct (Entry.authorized (file g) (exports g) k vs _ first
        ltac:(intros ->;exact E) H) as [P [n [K [W J]]]].
      split;[exact P|]. unfold key. now rewrite K;cbn [option_map];rewrite W,J.
  Qed.
  Lemma exposed g k j vs r:ready g ->
    Exports.exposed (ast g) (exports g) k j vs r ->
    Entry.request (file g) (exports g) (map Byte.to_N k) (map Linear.raw vs)=
      Some (Session.Request (Some k) j vs r).
  Proof.
    intros H [n [J T]]. destruct (typed _ H) as [_ [_ [_ [_ [_ [_ [U _]]]]]]].
    exact (Entry.present _ _ _ _ _ _ _ U J T).
  Qed.
  Theorem picked g first a:ready g -> permits g first a -> choose g first (key a)=Some a.
  Proof.
    destruct a as [[k|] j vs r];unfold permits,Session.permitted,Session.permits,choose,key,mandatory;
      cbn [Session.key Session.index Session.args Session.result option_map].
    all:intros T [_ E];destruct first;cbn [Exports.first] in E.
    - destruct E as [A X]. rewrite (proj2 (Entry.absent _) A). exact (exposed _ _ _ _ _ T X).
    - exact (exposed _ _ _ _ _ T E).
    - destruct E as [A [-> ->]]. change (Binary.start (file g)=Some (Exports.starts j)) in A.
      unfold Entry.start. now rewrite A.
    - contradiction.
  Qed.
  Lemma native g first a:permits g first a -> EchoGuest.permitted g a=true ->
    EchoGuest.permission g first a.
  Proof. intros [_ W] A. exact (conj (proj1 (Nat.leb_le _ _) A) W). Qed.
  Definition signature g a:=
    nth_error (types g) (Session.index a)=Some (Tf (map typeof (Session.args a)) (sigs (Session.result a))).
  Lemma start g a:ready g -> mod_start (ast g)=Some (Exports.starts (Session.index a)) ->
    Session.args a=[] -> Session.result a=None -> signature g a.
  Proof.
    intros R J V T. unfold signature. rewrite V,T.
    destruct (Deploy.specification _ _ _ (proj1 (typed _ R))) as [_ [_ [K _]]]. rewrite J in K.
    cbn [pred_option module_start_typing Exports.starts modstart_func] in K.
    apply andb_true_iff in K as [_ L]. destruct (nth_error _ _) eqn:X in L;[|discriminate].
    apply Catalog.same_type in L. subst. exact X.
  Qed.
  Lemma named g k a:ready g ->
    Exports.exposed (ast g) (exports g) k (Session.index a) (Session.args a) (Session.result a) ->
    signature g a /\ Exports.lookup k (mod_exports (ast g))=Some (Exports.func (Session.index a)).
  Proof.
    intros H [n [J L]]. destruct (typed _ H) as [B [_ [_ [_ [_ [_ [X _]]]]]]].
    split;[|exact (Exports.unique _ _ _ X (nth_error_In _ _ J))].
    destruct (Deploy.specification _ _ _ B) as [_ [_ [_ K]]].
    destruct (Catalog.left _ _ _ _ _ K J) as [t [E V]].
    rewrite L in E. inversion E;subst t.
    cbn [modexp_desc Exports.func module_export_typing] in V.
    apply andb_true_iff in V as [_ G]. destruct (nth_error _ _) eqn:Y in G;[|discriminate].
    apply Catalog.same_type in G. subst. exact Y.
  Qed.
  Theorem typed_request g first a:ready g -> permits g first a -> signature g a.
  Proof.
    intros R [_ E]. destruct (Session.key a) as [k|],first.
    - exact (proj1 (named _ k a R (proj2 E))).
    - exact (proj1 (named _ k a R E)).
    - exact (start _ _ R (proj1 E) (proj1 (proj2 E)) (proj2 (proj2 E))).
    - contradiction.
  Qed.
  Definition cpu g a:=machine g (Session.index a) (Session.args a).
  Definition addr g a:=Deploy.target (initial g) (file g) (bindings g) (Session.index a).
  Definition selected g:=Session.selected (initial g) (file g) (bindings g).
  Lemma address g a:ready g -> signature g a ->
    nth_error (inst_funcs (inst (cpu g a))) (Session.index a)=Some (addr g a).
  Proof.
    intros H K. destruct (Catalog.right _ _ _ _ _ (StoreShape.funcs _ _ _ (objects _ H)) K)
      as [k [J _]].
    unfold HostPatch.shape in *. rewrite HostPatch.fresh in J.
    transitivity (Some k);[exact J|]. f_equal. symmetry. exact (@nth_error_nth _ _ _ _ 0%nat J).
  Qed.
  Theorem resolved g first a:ready g -> permits g first a -> selected g a.
  Proof.
    intros R E. pose proof (address g a R (typed_request _ _ _ R E)) as J.
    destruct E as [_ E]. unfold selected,Session.selected. fold (ast g).
    destruct (Session.key a) as [k|],first.
    - rewrite Exports.publish,(proj2 (named _ k a R (proj2 E))). reflexivity.
    - rewrite Exports.publish,(proj2 (named _ k a R E)). reflexivity.
    - destruct E as [K V]. split;[|exact V]. unfold Instantiate.start. fold (ast g) in K. rewrite K. exact J.
    - contradiction.
  Qed.
  Lemma small g a:ready g -> signature g a -> N.of_nat (Session.index a)<2^32.
  Proof.
    intros R T. pose proof (Variables.present _ _ _ (address _ _ R T)) as J.
    pose proof (Descriptors.indices _ _ _ _ (Deploy.addresses _ _ _ _ _ _ (fits _ R))) as I.
    change (Declarations.len (inst_funcs (inst (cpu g a)))<=Records.null) in I.
    unfold Variables.indexed in J. unfold Declarations.len,Records.null in I. lia.
  Qed.
End EchoChoice.
