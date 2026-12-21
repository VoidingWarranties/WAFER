(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Logic.
From Coq Require Import NArith Lia List Bool.
Import ListNotations Processor Mirror.
Module Clock.
  Local Open Scope N_scope.
  Lemma output_erasure : original Logic.Bus.pins = Bus.pins.
  Proof. reflexivity. Qed.
  Lemma engine_erasure : original Logic.Engine.cycle = Engine.cycle.
  Proof. reflexivity. Qed.
  Lemma numeric_erasure : original Logic.Numeric.cycle = Numeric.cycle.
  Proof. reflexivity. Qed.
  Lemma erasure r : original (Logic.program r) =
    (if observation r then Bus.pins else Processor.update).
  Proof.
    unfold Logic.program. destruct (observation r); [exact output_erasure|].
    change (Hardware.either (Hardware.pin RstN)
      (Hardware.both (original Logic.Engine.cycle) (original Logic.Numeric.cycle))
      Processor.reset = Processor.update).
    now rewrite engine_erasure,numeric_erasure.
  Qed.
  Definition step (s:file) (p:pins) : file :=
    fun r => execute (Logic.program r) s p r.
  Local Opaque Processor.rule_step Processor.gate_step Logic.program.
  Theorem edge s p r :
    saved (rule_step s p) r = step (saved s) (sampled p) r.
  Proof.
    rewrite get_saved,Combinational.scheduled.
    unfold Combinational.result. rewrite <-erasure.
    exact (action s p (Logic.program r) r).
  Qed.
  Definition next (s:file) (p:pins) := cache (step s p).
  Lemma select s p r : next s p r = step s p r.
  Proof. apply get. Qed.
  Local Opaque step.
  Lemma cache_saved s : cache (saved s) = saved s.
  Proof. unfold saved. apply cache_eq. apply get. Qed.
  Theorem advance s p :
    saved (rule_step s p) = next (saved s) (sampled p).
  Proof.
    rewrite <-cache_saved. apply cache_eq,edge.
  Qed.
  Fixpoint stream (s:file) (ps:list inputs) :=
    match ps with
    | [] => []
    | p::ps => let t:=next s (sampled p) in t::stream t ps
    end.
  Theorem refinement s ps :
    map saved (Processor.trace rule_step s ps) = stream (saved s) ps.
  Proof.
    revert s. induction ps as [|p ps IH]; intro s; [reflexivity|].
    cbn [trace map stream]. now rewrite IH,advance.
  Qed.
  Definition bits (s:file) : packed_bank :=
    ContextEnv.(create) (V:=fun r => bits_t (width r)) (fun r => Bits.of_N (width r) (s r)).
  Lemma restore s : bits (saved s) = lower_r s.
  Proof.
    apply equiv_eq. intro i. unfold bits,Lowering.lower_r.
    rewrite getenv_create,getenv_map,get_saved,Bits.of_N_to_N. reflexivity.
  Qed.
  Theorem gates s ps :
    Processor.trace gate_step (lower_r s) ps = map bits (stream (saved s) ps).
  Proof.
    rewrite trace_compilation,<-refinement,map_map. apply map_ext.
    intro t. exact (eq_sym (restore t)).
  Qed.
End Clock.
