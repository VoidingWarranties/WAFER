(* SPDX-License-Identifier: Apache-2.0 *)
(* Interpret the very same catalog bytes as the boot ROM. Addresses
   are compact in the four independent Wasm store namespaces. *)
From Sable Require Export HostPool Claims.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module HostCatalog.
  Import HostPool.
  Local Open Scope N_scope.
  Definition add a p:=
    match a with
    | Claims.Function t=>Pool (t::funcs p) (tabs p) (mems p) (globs p)
    | Claims.Table l=>Pool (funcs p) (l::tabs p) (mems p) (globs p)
    | Claims.Memory l=>Pool (funcs p) (tabs p) (l::mems p) (globs p)
    | Claims.Global g=>Pool (funcs p) (tabs p) (mems p) (g::globs p) end.
  Fixpoint contents (e:Claims.env) :=
    match e with []=>empty|(_,x)::rest=>add x (contents rest) end.
  Fixpoint names (e:Claims.env) f t m g : Catalog.directory :=
    match e with
    | []=>[]
    | (k,x)::rest=>match x with
      | Claims.Function _=>(k,MED_func (Mk_funcidx f))::names rest (S f) t m g
      | Claims.Table _=>(k,MED_table (Mk_tableidx t))::names rest f (S t) m g
      | Claims.Memory _=>(k,MED_mem (Mk_memidx m))::names rest f t (S m) g
      | Claims.Global _=>(k,MED_global (Mk_globalidx g))::names rest f t m (S g) end end.
  Definition directory e:=names e O O O O.
  Definition store e:=state (contents e).
  Lemma size l:Claims.tabdim (table l)=l.
  Proof. unfold Claims.tabdim. rewrite slots. now destruct l. Qed.
  Lemma pages l:Claims.memdim (mem_mk l)=l.
  Proof. unfold Claims.memdim. rewrite memory_size. now destruct l. Qed.
  Lemma complete l:Claims.whole (mem_mk l).
  Proof. unfold Claims.whole. now rewrite memory_size,memory_length. Qed.
  Lemma bind e p:
    @Claims.synced EchoHost.hf
          (state (join p (contents e)))
      (names e (length (funcs p)) (length (tabs p)) (length (mems p)) (length (globs p))) e.
  Proof.
    revert p. induction e as [|[k [f|t|m|g]] e IH];intro p;[constructor|..].
    - constructor;[split;[reflexivity|]|].
      + exact (@Claims.fun_at EchoHost.hf
          (state (join p (add (Claims.Function f) (contents e))))
          (length (funcs p)) (function f) (direct function (funcs p) (funcs (contents e)) f)).
      + specialize (IH (plus_f p f)). unfold join,plus_f in IH. cbn [funcs tabs mems globs] in IH.
        rewrite app_length,<-app_assoc in IH. cbn [length] in IH. rewrite Nat.add_1_r in IH. exact IH.
    - constructor;[split;[reflexivity|]|].
      + pose proof (@Claims.tab_at EchoHost.hf
          (state (join p (add (Claims.Table t) (contents e))))
          (length (tabs p)) (table t) (direct table (tabs p) (tabs (contents e)) t)) as V.
        now rewrite size in V.
      + specialize (IH (plus_t p t)). unfold join,plus_t in IH. cbn [funcs tabs mems globs] in IH.
        rewrite app_length,<-app_assoc in IH. cbn [length] in IH. rewrite Nat.add_1_r in IH. exact IH.
    - constructor;[split;[reflexivity|]|].
      + pose proof (@Claims.mem_at EchoHost.hf
          (state (join p (add (Claims.Memory m) (contents e))))
          (length (mems p)) (mem_mk m) (direct mem_mk (mems p) (mems (contents e)) m) (complete m)) as V.
        now rewrite pages in V.
      + specialize (IH (plus_m p m)). unfold join,plus_m in IH. cbn [funcs tabs mems globs] in IH.
        rewrite app_length,<-app_assoc in IH. cbn [length] in IH. rewrite Nat.add_1_r in IH. exact IH.
    - constructor;[split;[reflexivity|apply Claims.glob_at;exact (first (globs p) (globs (contents e)) g)]|].
      specialize (IH (plus_g p g)). unfold join,plus_g in IH. cbn [funcs tabs mems globs] in IH.
      rewrite app_length,<-app_assoc in IH. cbn [length] in IH. rewrite Nat.add_1_r in IH. exact IH.
  Qed.
  Theorem agreement e:@Claims.synced EchoHost.hf (store e) (directory e) e.
  Proof. exact (bind e empty). Qed.
End HostCatalog.
