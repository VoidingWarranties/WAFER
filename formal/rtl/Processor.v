(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Control.
Require Import Koika.CompilerCorrectness.Correctness.
Import ListNotations.
Local Open Scope hw_scope.

Module Processor.
  Inductive rule_id := Observe | Tick.
  Definition bank := ContextEnv.(env_t) R.
  Definition packed_bank :=
    ContextEnv.(env_t) (fun r => bits (Lowering.lower_R R r)).
  Definition inputs := forall i, bits (input_width i).
  Definition sigma (pins : inputs) (i : input) : Sig_denote (Sigma i) :=
    fun _ => pins i.
  Definition fields := List.filter (fun r => negb (observation r)) registers.
  Definition reset : patch := fun r => Some (fun _ => lit (width r) 0).
  Definition update := either (pin RstN) (both Engine.cycle Numeric.cycle) reset.

  (* Observe uses the pre-edge state. Tick combines the two mutually
     dependent controllers under one atomic commit. Neither sees the
     other's new values. The enable pin is intentionally ignored by this
     macro and remains part of the input type. *)
  Definition rules (n : rule_id) : TypedSyntax.rule unit string string R Sigma :=
    match n with
    | Observe => emit Bus.pins [Out; IO; OE]
    | Tick => emit update fields
    end.
  Definition sched : scheduler := Observe |> Tick |> done.
  Definition internal (_ : rule_id) := false.
  Definition circuits := Compiler.compile_scheduler (fun n c => opt_constprop (opt_constprop c)) rules internal sched.
  Definition output r := ContextEnv.(getenv) circuits r.
  Definition rule_step (s : bank) (p : inputs) : bank :=
    interp_cycle (sigma p) rules sched s.
  Definition gate_step (s : packed_bank) (p : inputs) : packed_bank :=
    interp_circuits (sigma p) circuits s.

  Theorem edge (s : bank) (p : inputs) :
    gate_step (lower_r s) p = lower_r (rule_step s p).
  Proof.
    apply equiv_eq. intro r.
    unfold gate_step, interp_circuits, Lowering.lower_r.
    rewrite !getenv_map.
    exact (compiler_correct s (sigma p) (lco_compose lco_constprop lco_constprop) sched rules internal r).
  Qed.

  (* Deliver every sampled pin and every intermediate state, not only
     the end of the input stream. The three observations belong to the
     corresponding input edge. *)
  Fixpoint trace {T} (step : T -> inputs -> T) (s : T) (ps : list inputs) :=
    match ps with
    | [] => []
    | p :: tail => let s' := step s p in s' :: trace step s' tail
    end.
  Theorem trace_compilation (ps : list inputs) (s : bank) :
    trace gate_step (lower_r s) ps = List.map (@Lowering.lower_r _ R ContextEnv) (trace rule_step s ps).
  Proof.
    revert s. induction ps as [|p ps IH]; intro s; cbn [trace List.map].
    - reflexivity.
    - now rewrite edge, IH.
  Qed.

  (* Testbench-only combinational tap for numeric unit differential tests.
     Reuse a 64-bit destination in an entirely separate one-rule circuit. *)
  Definition probe_rules (_ : rule_id) : TypedSyntax.rule unit string string R Sigma :=
    emit (put Data Numeric.result) [Data].
  Definition probe := ContextEnv.(getenv)
    (Compiler.compile_scheduler (fun n c => opt_constprop (opt_constprop c)) probe_rules internal (Observe |> done)) Data.
End Processor.
