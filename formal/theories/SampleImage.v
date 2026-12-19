(* SPDX-License-Identifier: Apache-2.0 *)
(* Profile with type, function, export and code sections only. The
   constrained decoder also produces the actual byte PC for execution. *)
From Coq Require Import List ZArith Bool.
From Wasm Require Import datatypes operations interpreter_func
  instantiation_spec instantiation_func interp_instantiate_sound.
From Sable Require Import Reader BootDecode WasmPilot PilotFiles.
Import ListNotations Reader BootDecode.
Module SampleImage.
  Local Open Scope N_scope.
  Definition bytes := map N.of_nat PilotFiles.wasm_file.
  Definition decode : read decoded :=
    let! _ := expect 0 in let! _ := expect 97 in let! _ := expect 115 in let! _ := expect 109 in
    let! _ := expect 1 in let! _ := expect 0 in let! _ := expect 0 in let! _ := expect 0 in
    let! types := section 1 (vector signature) in
    let! funcs := section 3 (vector index) in
    let! exports := section 7 (vector read_export) in
    let! bodies := section 10 (vector read_body) in
    let! _ := check (Nat.eqb (length funcs) (length bodies)) in
    ret (Pack (Build_module types (map fun_decl (combine funcs bodies))
               [] [] [] [] [] None [] exports)
              (map entry bodies) (flat_map (fun b => snd (instructions b)) bodies)).
  Definition pc := 33.
  Example decoded_file : run decode bytes = Some (Pack WasmPilot.program [pc] []).
  Proof. vm_compute. reflexivity. Qed.
  Definition validated := exists ts, module_typing WasmPilot.program [] ts.
  Theorem typed : validated.
  Proof.
    exists [ET_func WasmPilot.sig]. apply module_type_checker_sound. vm_compute. reflexivity.
  Qed.
  Definition correct n :=
    run decode bytes = Some (Pack WasmPilot.program [pc] []) /\ validated /\
    WasmPilot.initialized /\
    lookup_exported_function WasmPilot.name
       (tt,WasmPilot.store,WasmPilot.inst,WasmPilot.exports) = Some WasmPilot.entry /\
    WasmPilot.runs (Z.of_N n).
  Theorem exact_result : correct 42.
  Proof.
    split; [exact decoded_file|]. split; [exact typed|]. split; [exact WasmPilot.prepare|].
    split; [exact WasmPilot.lookup|exact WasmPilot.invoke].
  Qed.
End SampleImage.
