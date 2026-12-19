(* SPDX-License-Identifier: Apache-2.0 *)
(* Exact, closed, no-import image. We use WasmCert's relational
   instantiation and small-step semantics, including invoke and return. *)
From Coq Require Import List ZArith Strings.Byte Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem interpreter_func
  instantiation_spec instantiation_func interp_instantiate_sound.
From Sable Require Import PilotFiles.
Import ListNotations EmptyHost.

Module WasmPilot.
  Definition i32 (z : Z) := VAL_int32 (Wasm_int.int_of_Z i32m z).
  Definition result (z : Z) := [AI_basic (BI_const (i32 z))].
  Definition sig := Tf [] [T_i32].
  Definition body := [BI_const (i32 40); BI_const (i32 2);
                      BI_binop T_i32 (Binop_i BOI_add)].
  Definition name := [Byte.x61;Byte.x64;Byte.x64].
  Definition exports := [Build_module_export name (MED_func (Mk_funcidx 0))].
  Definition program := Build_module [sig]
    [Build_module_func (Mk_typeidx 0) [] body] [] [] [] [] [] None [] exports.
  Definition inst := Build_instance [sig] [0] [] [] [].
  Definition store : EmptyHost.store_record :=
    {| s_funcs := [FC_func_native inst sig [] body];
       s_tables := []; s_mems := []; s_globals := [] |}.
  Definition frame0 := Build_frame [] inst.

  (* This is a single audited encoding, not a general binary parser. *)
  Definition encoding : list nat :=
    [0;97;115;109;1;0;0;0;
     1;5;1;96;0;1;127;
     3;2;1;0;
     7;7;1;3;97;100;100;0;0;
     10;9;1;7;0;65;40;65;2;106;11].
  Example exact_bytes : wasm_file = encoding.
  Proof. reflexivity. Qed.

  Definition initialized :=
    instantiate host_function_eqType host_instance empty_store_record program []
                ((store,inst,exports),None).
  Theorem prepare : initialized.
  Proof.
    apply interp_instantiate_imp_instantiate. vm_compute. reflexivity.
  Qed.

  Definition config (es : list administrative_instruction) :=
    (tt,store,frame0,es).
  Definition entry := config [AI_invoke 0].
  Example lookup :
    lookup_exported_function name (tt,store,inst,exports) = Some entry.
  Proof. vm_compute. reflexivity. Qed.

  Lemma add : reduce_simple (to_e_list body) (result 42).
  Proof. apply rs_binop_success. vm_compute. reflexivity. Qed.

  Definition runs (z : Z) :=
    @reduce_trans host_function_eqType host_instance entry (config (result z)).
  Theorem invoke : runs 42.
  Proof.
    unfold runs, reduce_trans.
    eapply rt_trans with (y := config [AI_local 1 frame0 [AI_basic (BI_block sig body)]]).
    { apply rt_step. cbn [reduce_tuple config entry].
      eapply r_invoke_native with (ves:=[]) (vcs:=[]) (ts:=[]) (zs:=[])
        (t1s:=[]) (i:=inst) (n:=0) (k:=0)
        (cl:=FC_func_native inst sig [] body); reflexivity. }
    eapply rt_trans with (y := config [AI_local 1 frame0 [AI_label 1 [] (to_e_list body)]]).
    { apply rt_step. cbn [reduce_tuple config].
      apply r_local. apply r_simple. eapply rs_block with (vs:=[]) (n:=0); reflexivity. }
    eapply rt_trans with (y := config [AI_local 1 frame0 [AI_label 1 [] (result 42)]]).
    { apply rt_step. cbn [reduce_tuple config].
      apply r_local.
      eapply r_label with (lh:=LH_rec [] 1 [] (LH_base [] []) [])
        (es:=to_e_list body) (es':=result 42); [apply r_simple; exact add | reflexivity | reflexivity]. }
    eapply rt_trans with (y := config [AI_local 1 frame0 (result 42)]).
    { apply rt_step. cbn [reduce_tuple config].
      apply r_local. apply r_simple. apply rs_label_const. reflexivity. }
    apply rt_step. cbn [reduce_tuple config]. apply r_simple.
    apply rs_local_const; reflexivity.
  Qed.
End WasmPilot.
