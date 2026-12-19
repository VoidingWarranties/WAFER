(* SPDX-License-Identifier: Apache-2.0 *)
(* One stage of the pilot. x, y and carry are the stage inputs before the
   edge. The observation is result after commit, in low-bit-first order. *)
Require Import Koika.Frontend Koika.CompilerCorrectness.Correctness.

Module Slice.
  Inductive reg := X | Y | Carry | Result.
  Inductive rule_id := Add.
  Definition R (i : reg) :=
    match i with Result => bits_t 2 | _ => bits_t 1 end.
  Definition add : uaction reg empty_ext_fn_t :=
    {{ let a := read0(X) in
       let b := read0(Y) in
       let c := read0(Carry) in
       let p := a ^ b in
       write0(Result, ((a && b) || (p && c)) ++ (p ^ c)) }}.
  Definition rules := tc_rules R empty_Sigma (fun _ : rule_id => add).
  Definition sched : scheduler := Add |> done.
  Definition internal (_ : rule_id) := false.
  Definition circuit := compile_scheduler rules internal sched.
  Definition one (x : bool) : bits 1 := @vect_cons bool 0 x vect_nil.
  Definition pre (x y c : bool) (i : reg) : R i :=
    match i as r return R r with
    | X => one x | Y => one y | Carry => one c
    | Result => @Bits.zero 2
    end.
  Definition state x y c := ContextEnv.(create) (pre x y c).
  Definition rule_bits x y c : bits 2 :=
    bits_of_value (ContextEnv.(getenv)
      (interp_cycle empty_sigma rules sched (state x y c)) Result).
  Definition circuit_bits x y c : bits 2 :=
    interp_circuit (lower_r (state x y c)) (Lowering.lower_sigma empty_sigma)
      (ContextEnv.(getenv) circuit Result).
  Lemma compile_ok x y c : circuit_bits x y c = rule_bits x y c.
  Proof.
    exact (compiler_correct (state x y c) empty_sigma lco_constprop
                            sched rules internal Result).
  Qed.
  Definition pair (v : bits 2) : bool * bool := (v.(vhd), v.(vtl).(vhd)).
  Definition actual x y c := pair (circuit_bits x y c).
  Definition intended x y c := pair (rule_bits x y c).

  Lemma truth_table x y c : intended x y c =
     (xorb (xorb x y) c, orb (andb x y) (andb (xorb x y) c)).
  Proof. destruct x, y, c; vm_compute; reflexivity. Qed.
End Slice.
