(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolve by both UTF-8 byte strings. Addresses are store identities.
   Two bindings may intentionally designate the same object. *)
From Sable Require Export Mvp.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Catalog.
  Definition label := (name * name)%type.
  Definition requested x : label := (imp_module x,imp_name x).
  Definition directory := list (label*v_ext).
  Definition same (x y:label) : {x=y}+{x<>y}.
  Proof. decide equality;apply Mvp.names_equal. Defined.
  Fixpoint find (d:directory) (q:label) :=
    match d with
    | []=>None
    | (k,v)::xs=>if same q k then Some v else find xs q end.
  Definition resolve d xs := list_extra.those (map (fun x=>find d (requested x)) xs).
  Lemma present d k v : find d k=Some v -> In (k,v) d.
  Proof.
    induction d as [|[j a] d IH];[discriminate|]. cbn [find].
    destruct (same k j);[intros E;inversion E;subst;left;reflexivity|intro E;right;auto].
  Qed.
  Lemma first d k v : NoDup (map fst d) -> In (k,v) d -> find d k=Some v.
  Proof.
    induction d as [|[j a] d IH];[intros _ []|]. intros U E. inversion U as [|? ? H1 H2];subst.
    cbn [find]. destruct (same k j) as [->|D];destruct E as [E|E].
    - congruence.
    - exfalso. apply H1. exact (in_map fst d (j,v) E).
    - congruence.
    - now apply IH.
  Qed.
  Lemma named d xs vs : resolve d xs=Some vs <->
    Forall2 (fun x v=>find d (requested x)=Some v) xs vs.
  Proof. apply ModuleTypes.collect. Qed.
  Lemma all2 {A B} (f:A->B->bool) (P:A->B->Prop) xs ys :
    (forall x y,f x y=true <-> P x y) ->
    (seq.all2 f xs ys=true <-> Forall2 P xs ys).
  Proof.
    intro H. revert ys. induction xs as [|x xs IH]; intros [|y ys];cbn [seq.all2];
      try (split;[discriminate|inversion 1]);[split;constructor|].
    rewrite andb_true_iff,H,IH. split; [intros [];constructor|intro U;inversion U]; auto.
  Qed.
  Lemma same_type {T:eqtype.Equality.type} (x y:eqtype.Equality.sort T) :
    eqtype.eq_op x y=true <-> x=y.
  Proof. split; [apply (ssrbool.elimT eqtype.eqP)|apply (ssrbool.introT eqtype.eqP)]. Qed.

  Section Match.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Definition matches (s:store) (v:v_ext) (t:extern_t) :=
      match v,t with
      | MED_func (Mk_funcidx i),ET_func tf=>
        match nth_error (s_funcs s) i with
        | Some f=>eqtype.eq_op tf (@cl_type hf f)|None=>false end
      | MED_table (Mk_tableidx i),ET_tab tabty=>
        match nth_error (s_tables s) i with
        | Some tab=>tab_typing tab tabty|None=>false end
      | MED_mem (Mk_memidx i),ET_mem mt=>
        match nth_error (s_mems s) i with
        | Some m=>mem_typing m mt|None=>false end
      | MED_global (Mk_globalidx i),ET_glob gt=>
        match nth_error (s_globals s) i with
        | Some g=>global_agree g gt|None=>false end
      | _,_=>false end.
    Lemma range {A} (xs:list A) i x : nth_error xs i=Some x ->
      ssrnat.leq (S i) (length xs)=true.
    Proof.
      intro E. apply (ssrbool.introT ssrnat.ltP),nth_error_Some. congruence.
    Qed.
    Lemma exact (s:store) v t : matches s v t=true <-> external_typing hf s v t.
    Proof.
      split.
      - destruct v as [[i]|[i]|[i]|[i]],t;cbn [matches];try discriminate;
          match goal with |- context [nth_error ?xs i] => destruct (nth_error xs i) eqn:E end;
          try discriminate;intro T;try apply same_type in T;
          [eapply ETY_func|eapply ETY_tab|eapply ETY_mem|eapply ETY_glob];
          (first [exact (range _ _ _ E)|exact E|exact T]).
      - intro T. destruct T;cbn [matches];rewrite H0;auto. now apply same_type.
    Qed.
    Definition link (s:store) d m is :=
      match resolve d (mod_imports m) with
      | Some vs=>if seq.all2 (matches s) vs is then Some vs else None
      | None=>None end.
    Definition linked (s:store) d m is vs :=
      Forall2 (fun x v=>find d (requested x)=Some v) (mod_imports m) vs /\
      Forall2 (external_typing hf s) vs is.
    Theorem accepts (s:store) d m is vs : link s d m is=Some vs <-> linked s d m is vs.
    Proof.
      unfold link,linked. rewrite <-named,<- (all2 _ _ vs is (exact s)).
      split.
      - destruct (resolve _ _) as [xs|] eqn:E;[|discriminate].
        destruct (seq.all2 _ _ _) eqn:U;[|discriminate]. intro T;inversion T;subst;auto.
      - intros [E U];now rewrite E,U.
    Qed.
    Theorem rejects (s:store) d m is : link s d m is=None <-> forall vs,~linked s d m is vs.
    Proof.
      split.
      - intros N vs H;apply accepts in H;congruence.
      - intro N;destruct (link _ _ _ _) eqn:E;[exfalso;eapply N,accepts;exact E|reflexivity].
    Qed.
  End Match.
  Definition functions vs:=map (fun '(Mk_funcidx i)=>i) (ext_funcs vs).
  Definition tables vs:=map (fun '(Mk_tableidx i)=>i) (ext_tabs vs).
  Definition memories vs:=map (fun '(Mk_memidx i)=>i) (ext_mems vs).
  Definition globals vs:=map (fun '(Mk_globalidx i)=>i) (ext_globs vs).
  Definition entry {A B} (ys:list A) (P:A->B->Prop) i t :=
    exists y,nth_error ys i=Some y /\ P y t.
  Definition glob (g:global) gt := typeof (g_val g)=tg_t gt /\ g_mut g=tg_mut gt.
  Definition table t ty := tab_typing t ty=true.
  Definition memory m ty := mem_typing m ty=true.
  Definition func {hf:eqtype.Equality.type} cl t := @cl_type hf cl=t.
  Lemma components {hf} st vs is : Forall2 (external_typing hf st) vs is ->
    Forall2 (entry (s_funcs st) (@func hf)) (functions vs) (ext_t_funcs is) /\
    Forall2 (entry (s_tables st) table) (tables vs) (ext_t_tabs is) /\
    Forall2 (entry (s_mems st) memory) (memories vs) (ext_t_mems is) /\
    Forall2 (entry (s_globals st) glob) (globals vs) (ext_t_globs is).
  Proof.
    intro T. induction T as [|v t vs is H T [F [A [M G]]]];[repeat split;constructor|].
    inversion H;subst;
      cbn [functions tables memories globals map ext_funcs ext_tabs ext_mems ext_globs
           ext_t_funcs ext_t_tabs ext_t_mems ext_t_globs seq.pmap];
      repeat split;try assumption;constructor;try assumption;
      unfold entry,func,table,memory,glob;eexists;split;try eassumption;auto.
    match goal with U:context [global_agree _ _] |- _=>
      unfold is_true,global_agree in U;rewrite andb_true_iff,!same_type in U end. intuition congruence.
  Qed.
  Lemma left {A B} (P:A->B->Prop) xs ys i x :
    Forall2 P xs ys -> nth_error xs i=Some x -> exists y,nth_error ys i=Some y /\ P x y.
  Proof.
    intro T. revert i. induction T;intros [|i] E;try discriminate;
      cbn [nth_error] in *; [inversion E;subst;eauto|auto].
  Qed.
  Lemma right {A B} (P:A->B->Prop) xs ys i y :
    Forall2 P xs ys -> nth_error ys i=Some y -> exists x,nth_error xs i=Some x /\ P x y.
  Proof.
    intro T. revert i. induction T;intros [|i] E;try discriminate;
      cbn [nth_error] in *; [inversion E;subst;eauto|auto].
  Qed.
End Catalog.
