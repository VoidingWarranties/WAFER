(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List ZArith Bool Strings.Byte.
From Wasm Require Import datatypes operations instantiation_spec instantiation_func
  interp_instantiate_sound.
From WAFER Require Import Reader BootDecode BootFiles.
Import ListNotations Reader BootDecode.
Local Open Scope N_scope.

Module BootImage.
Definition code (t:value_type) : N :=
  match t with T_i32 => 127 | T_i64 => 126 | T_f32 => 125 | T_f64 => 124 end.
Definition type_row (t:function_type) : list N :=
  let '(Tf ps rs) := t in 1 :: N.of_nat (length ps) :: map code (ps ++ rs).
Definition func_row (p:module_func*N) : list N :=
  let '(f,addr) := p in let '(Mk_typeidx i) := modfunc_type f in
  [2; N.of_nat i; addr; N.of_nat (length (modfunc_locals f))].
Definition limits_row (tag:N) (l:limits) : list N :=
  match lim_max l with Some hi => [tag;lim_min l;hi] | None => [] end.
Definition initial (e:expr) : N :=
  match e with
  | [BI_const (VAL_int32 n)] => Z.to_N (Wasm_int.Int32.unsigned n)
  | _ => 4294967296
  end.
Definition global_row (g:module_glob) : list N :=
  let '(Build_global_type m t) := modglob_type g in
  [5;code t;match m with MUT_mut => 1 | MUT_immut => 0 end;initial (modglob_init g)].
Definition export_row (gs:list module_glob) (e:module_export) : list N :=
  let name := map Byte.to_N (modexp_name e) in
  match modexp_desc e with
  | MED_func (Mk_funcidx i) => 6::0::N.of_nat i::name
  | MED_mem (Mk_memidx i) => 6::2::N.of_nat i::name
  | MED_global (Mk_globalidx i) =>
      match nth_error gs i with
      | Some g => 6::3::initial (modglob_init g)::name
      | None => []
      end
  | _ => []
  end.
Definition data_row (d:module_data) : list N :=
  let '(Mk_memidx i) := moddata_data d in
  7::N.of_nat i::initial (moddata_offset d)::map Byte.to_N (moddata_init d).
Definition block_row (triple:N*N*N) : list N :=
  let '(p,q,r) := triple in [8;p;q;r].
Definition image (x:decoded) : list (list N) :=
  let m := ast x in
  map type_row (mod_types m) ++
  map func_row (combine (mod_funcs m) (entries x)) ++
  map (fun t => limits_row 3 (tt_limits (modtab_type t))) (mod_tables m) ++
  map (limits_row 4) (mod_mems m) ++
  map global_row (mod_globals m) ++
  map (export_row (mod_globals m)) (mod_exports m) ++
  map data_row (mod_data m) ++ map block_row (boundaries x).

Definition recognized (x:decoded) :=
  match module_type_checker (ast x) with Some ([],_) => true | _ => false end.
Definition success :=
  match run rom boot_bytes with Some x => recognized x | None => false end.

Example check_image : option_map image (run rom boot_bytes) = Some boot_descriptor.
Proof. vm_compute. reflexivity. Qed.
Example check_types : success = true.
Proof. vm_compute. reflexivity. Qed.

Lemma checked_image (d:option decoded) rows :
  option_map image d = Some rows ->
  (match d with Some x => recognized x | None => false end) = true ->
  exists x ts, d = Some x /\ image x = rows /\ module_typing (ast x) [] ts.
Proof.
  destruct d as [x|]; [|discriminate].
  intros H T. unfold recognized in T.
  destruct (module_type_checker (ast x)) as [[[|i is] ts]|] eqn:M; [|discriminate|discriminate].
  exists x,ts. split; [reflexivity|]. split.
  - injection H. trivial.
  - apply module_type_checker_sound. exact M.
Qed.
Theorem frozen_rom :
  exists x ts, run rom boot_bytes = Some x /\ image x = boot_descriptor /\
               module_typing (ast x) [] ts.
Proof. apply checked_image; [exact check_image | exact check_types]. Qed.
End BootImage.
