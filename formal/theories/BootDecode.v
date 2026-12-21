(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent decoder for the restricted language of the immutable boot
   ROM. Its output is WasmCert syntax, together with concrete byte indices.
   Unsupported sections and instructions cause rejection. *)
From Coq Require Import List ZArith Bool Strings.Byte.
From Wasm Require Import datatypes operations.
From WAFER Require Import Reader.
Import ListNotations Reader.
Local Open Scope N_scope.

Module BootDecode.
Definition octet : read Byte.byte :=
  let! b := byte in match Byte.of_N b with Some x => ret x | None => fail end.

Definition ty (n:N) : read value_type :=
  match n with 127 => ret T_i32 | 126 => ret T_i64 | _ => fail end.
Definition read_type := let! n := byte in ty n.
Definition signature : read function_type :=
  let! _ := expect 96 in let! args := vector read_type in
  let! rs := vector read_type in ret (Tf args rs).
Definition read_limits : read limits :=
  let! _ := expect 1 in let! lo := u32 in let! hi := u32 in
  ret (Build_limits lo (Some hi)).
Definition read_table : read module_table :=
  let! _ := expect 112 in let! l := read_limits in
  ret (Build_module_table (Build_table_type l ELT_funcref)).
Definition i32 (v:Z) := BI_const (VAL_int32 (Wasm_int.int_of_Z i32m v)).
Definition i64 (v:Z) := BI_const (VAL_int64 (Wasm_int.int_of_Z i64m v)).
Definition constant : read Z :=
  let! _ := expect 65 in let! v := leb true 32 in let! _ := expect 11 in ret v.
Definition read_global : read module_glob :=
  let! _ := expect 127 in let! m := byte in let! _ := check (m <? 2) in
  let! v := constant in
  ret (Build_module_glob (Build_global_type (if m =? 0 then MUT_immut else MUT_mut)
                      T_i32) [i32 v]).
Definition read_export : read module_export :=
  let! n := vector octet in let! k := byte in let! idx := index in
  let! d := (match k with
  | 0 => ret (MED_func (Mk_funcidx idx)) | 2 => ret (MED_mem (Mk_memidx idx))
  | 3 => ret (MED_global (Mk_globalidx idx)) | _ => fail end) in
  ret (Build_module_export n d).
Definition read_data : read module_data :=
  let! m := index in let! base := constant in let! bs := vector octet in
  ret (Build_module_data (Mk_memidx m) [i32 base] bs).

Definition indexed (f:nat -> basic_instruction) : read basic_instruction :=
  let! i := index in ret (f i).
Definition memarg (f:N -> N -> basic_instruction) : read basic_instruction :=
  let! a := u32 in let! o := u32 in ret (f a o).
Definition relation t r := ret (BI_relop t (Relop_i r)).
Definition binary t b := ret (BI_binop t (Binop_i b)).
Definition plain (op:N) : read basic_instruction :=
  match op with
  | 0 => ret BI_unreachable
  | 1 => ret BI_nop
  | 12 => indexed BI_br
  | 13 => indexed BI_br_if
  | 14 => let! ls := vector index in indexed (BI_br_table ls)
  | 15 => ret BI_return
  | 16 => indexed BI_call
  | 26 => ret BI_drop
  | 27 => ret BI_select
  | 32 => indexed BI_get_local
  | 33 => indexed BI_set_local
  | 34 => indexed BI_tee_local
  | 35 => indexed BI_get_global
  | 36 => indexed BI_set_global
  | 40 => memarg (BI_load T_i32 None)
  | 41 => memarg (BI_load T_i64 None)
  | 44 => memarg (BI_load T_i32 (Some (Tp_i8, SX_S)))
  | 45 => memarg (BI_load T_i32 (Some (Tp_i8, SX_U)))
  | 49 => memarg (BI_load T_i64 (Some (Tp_i8, SX_U)))
  | 53 => memarg (BI_load T_i64 (Some (Tp_i32, SX_U)))
  | 54 => memarg (BI_store T_i32 None)
  | 55 => memarg (BI_store T_i64 None)
  | 58 => memarg (BI_store T_i32 (Some Tp_i8))
  | 65 => let! v := leb true 32 in ret (i32 v)
  | 66 => let! v := leb true 64 in ret (i64 v)
  | 69 => ret (BI_testop T_i32 TO_eqz)
  | 70 => relation T_i32 ROI_eq
  | 71 => relation T_i32 ROI_ne
  | 73 => relation T_i32 (ROI_lt SX_U)
  | 74 => relation T_i32 (ROI_gt SX_S)
  | 75 => relation T_i32 (ROI_gt SX_U)
  | 77 => relation T_i32 (ROI_le SX_U)
  | 79 => relation T_i32 (ROI_ge SX_U)
  | 82 => relation T_i64 ROI_ne
  | 86 => relation T_i64 (ROI_gt SX_U)
  | 106 => binary T_i32 BOI_add
  | 107 => binary T_i32 BOI_sub
  | 108 => binary T_i32 BOI_mul
  | 110 => binary T_i32 (BOI_div SX_U)
  | 113 => binary T_i32 BOI_and
  | 114 => binary T_i32 BOI_or
  | 115 => binary T_i32 BOI_xor
  | 116 => binary T_i32 BOI_shl
  | 118 => binary T_i32 (BOI_shr SX_U)
  | 124 => binary T_i64 BOI_add
  | 131 => binary T_i64 BOI_and
  | 132 => binary T_i64 BOI_or
  | 134 => binary T_i64 BOI_shl
  | 136 => binary T_i64 (BOI_shr SX_U)
  | 167 => ret (BI_cvtop T_i32 CVO_convert T_i64 (Some SX_U))
  | 173 => ret (BI_cvtop T_i64 CVO_convert T_i32 (Some SX_U))
  | _ => fail
  end.

Definition blocks := list (N * N * N).
Definition annotated := (list basic_instruction * blocks)%type.
Definition block_type : read function_type :=
  let! n := byte in
  if n =? 64 then ret (Tf [] []) else let! t := ty n in ret (Tf [] [t]).

(* The bootstrap has no if/else. Its block and loop alternate PCs point
   at end. Top-level end belongs to the function, with no block record. *)
Fixpoint exprs (fuel:nat) : read annotated :=
  match fuel with
  | O => fail
  | S k =>
    let! at0 := here in let! op := byte in
    if op =? 11 then ret ([],[]) else
    if (op =? 2) || (op =? 3) then
      let! t := block_type in let! inner := exprs k in let! after := here in
      let! tail := exprs k in
      let body := (if op =? 2 then BI_block else BI_loop) t (fst inner) in
      ret (body :: fst tail, (at0,after,N.pred after) :: snd inner ++ snd tail)
    else let! x := plain op in let! tail := exprs k in
         ret (x :: fst tail, snd tail)
  end.
Definition local_group :=
  let! n := index in let! t := read_type in ret (repeat t n).
Record code := Body { entry : N; slots : list value_type; instructions : annotated }.
Definition read_body : read code :=
  sized (let! xs := vector local_group in let! addr := here in
         let! es := exprs 4096 in ret (Body addr (concat xs) es)).
Definition fun_decl (pair:nat*code) : module_func :=
  let b := snd pair in
  Build_module_func (Mk_typeidx (fst pair)) (slots b) (fst (instructions b)).
Record decoded := Pack {
  ast : module;
  entries : list N;
  boundaries : blocks
}.
Definition rom : read decoded :=
  let! _ := expect 0 in let! _ := expect 97 in let! _ := expect 115 in let! _ := expect 109 in
  let! _ := expect 1 in let! _ := expect 0 in let! _ := expect 0 in let! _ := expect 0 in
  let! types := section 1 (vector signature) in
  let! funcs := section 3 (vector index) in
  let! tables := section 4 (vector read_table) in
  let! memories := section 5 (vector read_limits) in
  let! globals := section 6 (vector read_global) in
  let! exports := section 7 (vector read_export) in
  let! bodies := section 10 (vector read_body) in
  let! _ := check (Nat.eqb (length funcs) (length bodies)) in
  let! data := section 11 (vector read_data) in
  let fs := map fun_decl (combine funcs bodies) in
  ret (Pack (Build_module types fs tables memories globals [] data None [] exports)
      (map entry bodies) (flat_map (fun b => snd (instructions b)) bodies)).
End BootDecode.
