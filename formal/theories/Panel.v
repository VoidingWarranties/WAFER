(* SPDX-License-Identifier: Apache-2.0 *)
(* A wiring harness over GDS macro intervals. Every service cycle
   includes the external guard and the actual store interface. At a
   boundary the guard must hold reset and suppress store requests. *)
From WAFER Require Export MacroRun TreeBenchCalls.
From Coq Require Import List NArith Bool.
Import ListNotations TreeBench.
Module Panel.
  Local Open Scope N_scope.
  Local Opaque TreeGuardRun.output TreeGuardRun.latch TreeGuardLink.connected
    PowerModel.circuit GateDialogue.history Sequential.tick.
  Record log:=Log {stimuli:list Processor.inputs; dialogue:MacroRun.traffic}.
  Definition empty:=Log [] [].
  Definition plus l k:=Log (stimuli l++stimuli k) (dialogue l++dialogue k).
  Definition single w:=Log [TreeGuardBus.reset] [(TreeGuardBus.reset,w)].
  Definition advance s ps u:=State (fold_left tick ps (chip s)) u.
  Definition pins (cmd:command) (w:Peripheral.lanes):=
    let x:=fst (fst w) in let f:=snd (fst w) in
    let push cold sealed prep ok start req:=TreeGuardBus.supply true
      (TreeGuardMode.Pins cold sealed prep ok start req x f (TreeGuardPort.Pins false false 0)) in
    match cmd with
    | Cold=>push false false false false false false
    | Wait=>push true true false false false false
    | Admit start=>push true true true true start false
    | Deny=>push true true true false false false
    | Launch=>push true true false false false true end.
  Lemma input s c:pins c (sample s)=TreeBench.pins s c.
  Proof. reflexivity. Qed.
  Lemma strobe s:GateDialogue.history PowerModel.circuit (chip s) [TreeGuardBus.reset]=
    [(TreeGuardBus.reset,sample s)].
  Proof. reflexivity. Qed.
  Lemma pair (w y:Peripheral.lanes):[(TreeGuardBus.reset,w)]=[(TreeGuardBus.reset,y)] -> w=y.
  Proof. now injection 1. Qed.
  Definition rest a:=match Session.key a with None=>[Wait;Wait]|Some _=>[Launch;Wait;Wait] end.
  Definition cold_start:=[Cold;Wait;Wait;Wait].
  Section Layout.
    Context (b:RouteScene.floor) (R:Contact.piece->Contact.piece->Prop).
    Definition physical s l u:=
      MacroRun.interval b R (chip s) (stimuli l) (dialogue l) (chip u).
    Definition control s c l:=exists w,
      l=single w /\ TreeGuardPhase.held (board s) (pins c w) /\
      board (pause s c)=TreeGuardRun.latch (board s) (pins c w) /\
      physical s l (pause s c).
    Fixpoint commands s cs l u:=match cs with
      | []=>l=empty /\ u=s
      | c::tail=>exists w k,control s c w /\ commands (pause s c) tail k u /\ l=plus w k end.
    Definition blocks {Y:Type} (io:Peripheral.port Y) m s ds ps h u y code:=
      physical s (Log ps h) (advance s ps u) /\
      TreeGuardLink.connected io (board s) m ds h u y code.
    Hypothesis B:RouteScene.read b.
    Hypothesis H:Connectivity.interpretation R.
    Lemma edge s l u:physical s l u <->
      dialogue l=GateDialogue.history PowerModel.circuit (chip s) (stimuli l) /\
      WireLevels.agrees (chip u) (CutState.after (chip s) (stimuli l)).
    Proof. exact (MacroRun.exact_interval _ _ B H _ _ _ _). Qed.
    Lemma silence s:physical s empty s.
    Proof. apply edge. split;[reflexivity|exact (fun _=>eq_refl)]. Qed.
    Lemma join s l v k u:physical s l v -> physical v k u -> physical s (plus l k) u.
    Proof. exact (MacroRun.join _ _ B H _ _ _ _ _ _ _). Qed.
    Lemma boundary s c l:control s c l <-> held s c /\ l=single (sample s).
    Proof.
      split.
      - intros [w [-> [G [_ P]]]]. pose proof (proj1 (proj1 (edge _ _ _) P)) as E.
        cbn [dialogue stimuli single] in E. rewrite strobe in E.
        rewrite (pair _ _ E) in G |- *. rewrite input in G. exact (conj G eq_refl).
      - intros [G ->]. exists (sample s). split;[reflexivity|]. rewrite input.
        split;[exact G|]. split;[reflexivity|]. apply edge.
        exact (conj (eq_sym (strobe s)) (fun _=>eq_refl)).
    Qed.
    Theorem readout s cs l u:commands s cs l u -> physical s l u.
    Proof.
      revert s l. induction cs as [|c cs IH];intros s l X.
      - destruct X as [-> ->]. apply silence.
      - destruct X as [w [k [[y [_ [_ [_ P]]]] [T ->]]]].
        exact (join s w _ _ _ P (IH _ _ T)).
    Qed.
    Definition idle s cs u:=exists l,commands s cs l u.
    Lemma none s:idle s [] s.
    Proof. exists empty. exact (conj eq_refl eq_refl). Qed.
    Lemma more s c cs u:held s c -> idle (pause s c) cs u -> idle s (c::cs) u.
    Proof.
      intros G [k T]. exists (plus (single (sample s)) k),(single (sample s)),k.
      exact (conj (proj2 (boundary _ _ _) (conj G eq_refl)) (conj T eq_refl)).
    Qed.
    Lemma one s c:held s c -> idle s [c] (pause s c).
    Proof. intro G. exact (more _ _ _ _ G (none _)). Qed.
    Theorem reset s:idle s cold_start (armed s).
    Proof.
      destruct (boot s) as [A [C [D [E _]]]].
      exact (more _ _ _ _ A (more _ _ _ _ C (more _ _ _ _ D (one _ _ E)))).
    Qed.
    Theorem launch s a:TreeBenchCalls.interlock s a ->
      idle s (rest a) (TreeBenchCalls.active s a).
    Proof.
      intros [Q [F [G _]]]. unfold rest,TreeBenchCalls.active,TreeBenchCalls.gap,TreeBenchCalls.select in *.
      destruct (Session.key a).
      - exact (more _ _ _ _ Q (more _ _ _ _ F (one _ _ G))).
      - exact (more _ _ _ _ F (one _ _ G)).
    Qed.
    Theorem service {Y:Type} (io:Peripheral.port Y) m s ds ps u y code:
      (exists h,blocks io m s ds ps h u y code) <->
      TreeGuardLink.connected io (board s) m ds (GateDialogue.history PowerModel.circuit (chip s) ps)
        u y code.
    Proof.
      split.
      - intros [h [P T]]. pose proof (proj1 (proj1 (edge _ _ _) P)) as A.
        cbn [dialogue stimuli] in A. rewrite A in T. exact T.
      - intro W. exists (GateDialogue.history PowerModel.circuit (chip s) ps).
        split;[|exact W]. apply edge. exact (conj eq_refl (fun _=>eq_refl)).
    Qed.
  End Layout.
End Panel.
