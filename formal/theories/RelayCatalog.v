(* SPDX-License-Identifier: Apache-2.0 *)
(* Check the directory against the actual limits and globals. In
   particular the same registered memory may have grown between
   snapshots. Only an independent installation may omit the catalog. *)
From Sable Require Export RelayWorld.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayCatalog.
  Local Open Scope N_scope.
  Import EchoHost RelayWorld.
  Definition same (x y:Claims.object):{x=y}+{x<>y}.
  Proof. decide equality;auto using function_type_eq_dec,limits_eq_dec,global_eq_dec. Defined.
  Definition describe (s:store) (v:v_ext):option Claims.object:=match v with
    | MED_func (Mk_funcidx i)=>option_map (fun f=>Claims.Function (@cl_type hf f)) (nth_error (s_funcs s) i)
    | MED_table (Mk_tableidx i)=>option_map (fun t=>Claims.Table (Claims.tabdim t)) (nth_error (s_tables s) i)
    | MED_mem (Mk_memidx i)=>match nth_error (s_mems s) i with
      | Some m=>if memory_list.mem_length (mem_data m)=?mem_size m*65536
        then Some (Claims.Memory (Claims.memdim m)) else None
      | _=>None end
    | MED_global (Mk_globalidx i)=>option_map Claims.Global (nth_error (s_globals s) i)
    end.
  Lemma at_slot s v o:describe s v=Some o -> Claims.describes s v o.
  Proof.
    destruct v as [[i]|[i]|[i]|[i]];cbn [describe].
    all:destruct (nth_error _ _) as [f|] eqn:E;[|discriminate].
    - injection 1 as <-. now apply Claims.fun_at.
    - injection 1 as <-. now apply Claims.tab_at.
    - destruct (_=?_) eqn:K;[|discriminate]. injection 1 as <-.
      apply Claims.mem_at;[assumption|]. now apply N.eqb_eq.
    - injection 1 as <-. now apply Claims.glob_at.
  Qed.
  Fixpoint agrees s (d:Catalog.directory) (e:Claims.env):bool:=match d,e with
    | [],[]=>true
    | (k,v)::ds,(l,w)::es=>if Catalog.same k l then match describe s v with
      | Some x=>if same x w then agrees s ds es else false
      | _=>false end else false
    | _,_=>false end.
  Theorem exact s d e:agrees s d e=true -> Claims.synced s d e.
  Proof.
    revert e. induction d as [|[k v] d IH];intros [|[l w] e];cbn [agrees];
      try discriminate;[intro;constructor|].
    destruct (Catalog.same k l) as [->|];[|discriminate].
    destruct (describe s v) as [x|] eqn:E;[|discriminate].
    destruct (same x w) as [->|];[|discriminate]. intro H.
    constructor;[exact (conj eq_refl (at_slot _ _ _ E))|now apply IH].
  Qed.
  Definition empty xs:=match Mvp.examine Receipt.cap xs with
    | Mvp.Valid b _ _=>match mod_imports (Binary.ast b) with []=>true|_=>false end
    | _=>true end.
  Definition public w t:=if count t=?0 then [] else directory w.
  Definition include_all xs t:=if count t=?0 then empty xs else true.
  Lemma unchanged w xs t:include_all xs t=true ->
    @Install.run hf (live w) (public w t) Receipt.cap xs=
    @Install.run hf (live w) (directory w) Receipt.cap xs.
  Proof.
    unfold include_all,public. destruct (count t=?0);[|reflexivity].
    unfold empty,Install.run. destruct (Mvp.examine _ _) as [| | |f is es];try reflexivity.
    unfold Install.finish,Catalog.link. destruct (mod_imports _);[reflexivity|discriminate].
  Qed.
End RelayCatalog.
