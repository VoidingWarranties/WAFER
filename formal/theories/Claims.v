(* SPDX-License-Identifier: Apache-2.0 *)
(* Compact store descriptions. A match records the original slot, not
   merely the type or value. Equal values at different addresses remain
   distinguishable, and aliases are allowed. *)
From Sable Require Export Install Segments.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Claims.
  Local Open Scope N_scope.
  Inductive object :=
  | Function (t:function_type)
  | Table (l:datatypes.limits)
  | Memory (l:datatypes.limits)
  | Global (g:global).
  Definition env := list (Catalog.label*object).
  Definition slot := (nat*object)%type.
  Definition tabdim t := Build_limits (N.of_nat (tab_size t)) (table_max_opt t).
  Definition memdim m := Build_limits (mem_size m) (mem_max_opt m).
  Definition whole m := memory_list.mem_length (mem_data m)=mem_size m*65536.
  Definition matches (u:slot) (t:extern_t) :=
    match snd u,t with
    | Function f,ET_func tf=>eqtype.eq_op tf f
    | Table l,ET_tab ty=>limit_match l (tt_limits ty)
    | Memory l,ET_mem mt=>limit_match l mt
    | Global g,ET_glob gt=>global_agree g gt
    | _,_=>false end.
  Fixpoint choose (e:env) key : option slot :=
    match e with
    | []=>None
    | (k,a)::e'=>if Catalog.same key k then Some (O,a)
        else option_map (fun '(i,c)=>(S i,c)) (choose e' key) end.
  Fixpoint resolve (e:env) xs :=
    match xs with
    | []=>Some []
    | x::r=>match choose e (Catalog.requested x),resolve e r with
        | Some v,Some vs=>Some (v::vs)
        | _,_=>None end end.
  Definition link e m is :=
    match resolve e (mod_imports m) with
    | Some vs=>if seq.all2 matches vs is then Some vs else None
    | None=>None end.
  Definition together {A B} (P:A->B->Prop) (u:option A) (v:option B) :=
    match u,v with Some x,Some y=>P x y | None,None=>True | _,_=>False end.
  Lemma resolve_step d x xs :
    Catalog.resolve d (x::xs)=
    match Catalog.find d (Catalog.requested x),Catalog.resolve d xs with
    | Some v,Some vs=>Some (v::vs)
    | _,_=>None end.
  Proof.
    destruct (Catalog.resolve d (x::xs)) as [vs|] eqn:T.
    - apply Catalog.named in T. inversion T as [|? v ? r E K]; subst.
      apply Catalog.named in K. now rewrite E,K.
    - destruct (Catalog.find _ _) eqn:E; [|reflexivity].
      destruct (Catalog.resolve d xs) eqn:K; [|reflexivity]. apply Catalog.named in K.
      assert (U:Catalog.resolve d (x::xs)=Some (v::l)) by (apply Catalog.named;now constructor).
      congruence.
  Qed.
  Section Agreement.
    Context {hf:eqtype.Equality.type}.
    Variable s:store_record (eqtype.Equality.sort hf).
    Inductive describes : v_ext -> object -> Prop :=
    | fun_at k f : nth_error (s_funcs s) k=Some f ->
        describes (MED_func (Mk_funcidx k)) (Function (@cl_type hf f))
    | tab_at k t : nth_error (s_tables s) k=Some t ->
        describes (MED_table (Mk_tableidx k)) (Table (tabdim t))
    | mem_at k m : nth_error (s_mems s) k=Some m -> whole m ->
        describes (MED_mem (Mk_memidx k)) (Memory (memdim m))
    | glob_at k g : nth_error (s_globals s) k=Some g ->
        describes (MED_global (Mk_globalidx k)) (Global g).
    Definition synced (d:Catalog.directory) (e:env) :=
      Forall2 (fun '(k,v) '(q,c) => k=q /\ describes v c) d e.
    Definition refers (d:Catalog.directory) (e:env) v (u:slot) :=
      describes v (snd u) /\ exists k,
        nth_error d (fst u)=Some (k,v) /\ nth_error e (fst u)=Some (k,snd u).
    Lemma lookup d e key : synced d e ->
      together (refers d e) (Catalog.find d key) (choose e key).
    Proof.
      intro R. induction R as [|[k v] [q c] d e [-> H] R IH]; [exact I|].
      cbn [Catalog.find choose]. destruct (Catalog.same key q).
      - split; [exact H|]. exists q. auto.
      - destruct (Catalog.find d key), (choose e key) as [[i a]|]; try contradiction; [|exact I].
        destruct IH as [U [j [E L]]]. split;[exact U|]. now exists j.
    Qed.
    Lemma resolution d e xs : synced d e ->
      together (Forall2 (refers d e)) (Catalog.resolve d xs) (resolve e xs).
    Proof.
      intro H. induction xs as [|x xs IH]; [constructor|].
      rewrite resolve_step. cbn [resolve].
      pose proof (lookup _ _ (Catalog.requested x) H) as Q.
      destruct (Catalog.find _ _),(choose _ _); try contradiction;[|exact I].
      destruct (Catalog.resolve d xs),(resolve e xs);try contradiction;[now constructor|exact I].
    Qed.
    Lemma fits v c n t : describes v c -> Catalog.matches s v t=matches (n,c) t.
    Proof.
      intro D. destruct D; destruct t; cbn [Catalog.matches matches snd];try reflexivity;
        now rewrite H.
    Qed.
    Lemma agree d e vs cs is : Forall2 (refers d e) vs cs ->
      seq.all2 (Catalog.matches s) vs is=seq.all2 matches cs is.
    Proof.
      intro T. revert is. induction T as [|v [i c] vs cs [H _] T IH];intros [|t is];
        cbn [seq.all2];try reflexivity. now rewrite (fits _ _ i _ H),IH.
    Qed.
    Theorem linking d e m is : synced d e ->
      together (Forall2 (refers d e)) (Catalog.link s d m is) (link e m is).
    Proof.
      intro H. unfold Catalog.link,link.
      pose proof (resolution d e (mod_imports m) H) as Q.
      destruct (Catalog.resolve d _),(resolve e _);try contradiction;[|exact I].
      rewrite (agree _ _ _ _ is Q). destruct (seq.all2 _ _ _);assumption || exact I.
    Qed.
  End Agreement.
  Fixpoint select {A} (f:object->option A) (us:list slot) : list (nat*A) :=
    match us with
    | []=>[]
    | (j,c)::r=>match f c with Some a=>(j,a)::select f r | None=>select f r end
    end.
  Definition functions:=select (fun c=>match c with Function t=>Some t|_=>None end).
  Definition tables:=select (fun c=>match c with Table l=>Some l|_=>None end).
  Definition memories:=select (fun c=>match c with Memory l=>Some l|_=>None end).
  Definition globals:=select (fun c=>match c with Global g=>Some g|_=>None end).
  Definition describes_mem (m:memory) l:=memdim m=l /\ whole m.
  Lemma projections {hf} (s:store_record (eqtype.Equality.sort hf)) d e vs cs :
    Forall2 (refers s d e) vs cs ->
    Forall2 (Catalog.entry (s_funcs s) (@Catalog.func hf))
      (Catalog.functions vs) (map snd (functions cs)) /\
    Forall2 (Catalog.entry (s_tables s) (fun t l=>tabdim t=l))
      (Catalog.tables vs) (map snd (tables cs)) /\
    Forall2 (Catalog.entry (s_mems s) describes_mem)
      (Catalog.memories vs) (map snd (memories cs)) /\
    Forall2 (Catalog.entry (s_globals s) eq)
      (Catalog.globals vs) (map snd (globals cs)).
  Proof.
    intro R. unfold functions,tables,memories,globals in *.
    induction R as [|v [i c] vs cs [D _] R [F [T [M G]]]]; [repeat split;constructor|].
    cbn [snd] in D. destruct D;
      cbn [Catalog.functions Catalog.tables Catalog.memories Catalog.globals map
        ext_funcs ext_tabs ext_mems ext_globs seq.pmap select snd];
      repeat split;try assumption; constructor;try assumption;
      unfold Catalog.entry,Catalog.func,describes_mem; eexists;split;try eassumption;auto.
  Qed.
End Claims.
