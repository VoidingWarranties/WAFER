(* SPDX-License-Identifier: Apache-2.0 *)
(* The demo board drives inputs before an edge and compares outputs
   after it. GateDialogue samples immediately before edges. One trailing
   observation exposes the final answer, independently of the next input. *)
From Sable Require Export PulseRun MetalProof Choice.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState.
Module BoardReplay.
  Local Open Scope N_scope.
  Local Opaque PowerModel.circuit PulseRun.advance PulseRun.sense
    GateDialogue.history Sequential.tick tick rule_step BankArray.view project observe.
  Record word:=Pins {ctl:N; rx:N; tx:N}.
  Definition reset a:=N.testbit (ctl a) 1.
  Definition drive a:inputs:=fun i=>Bits.of_N (input_width i)
    (match i with UI=>rx a | UIO=>N.land (ctl a) 1
     | RstN=>if reset a then 0 else 1 | Ena=>1 end).
  Definition expect a:Peripheral.lanes:=(tx a,N.land (ctl a) 252,252).
  Definition compare (x y:Peripheral.lanes):=
    let '(a,b,c):=x in let '(d,e,f):=y in
    (a=?d) && (b=?e) && (c=?f).
  Lemma equal x y:compare x y=true <-> x=y.
  Proof.
    destruct x as [[a b] c],y as [[d e] f]. unfold compare.
    rewrite !andb_true_iff,!N.eqb_eq. split;[intros [[-> ->] ->]|intros F;injection F as -> -> ->];easy.
  Qed.
  Fixpoint verify m xs:=match xs with
    | []=>true
    | a::ys=>let t:=PulseRun.advance m (drive a) in
      compare (PulseRun.sense t) (expect a) && verify t ys end.
  Definition stream xs p:=map drive xs++[p].
  Definition samples (h:MacroRun.traffic):=map snd (tl h).
  Lemma history b m xs p:BankArray.shape m -> project b=BankArray.view m ->
    verify m xs=true -> map snd (Closed.history b (stream xs p))=
      observe (project b)::map expect xs.
  Proof.
    revert b m. induction xs as [|a xs IH];intros b m A V G.
    - unfold stream. change (map snd (Closed.history b [p])=[observe (project b)]).
      rewrite Closed.head. reflexivity.
    - cbn [verify] in G. rewrite andb_true_iff,equal,PulseRun.pin in G.
      destruct (PulseRun.next m (drive a) A) as [K L].
      assert (J:project (rule_step b (drive a))=BankArray.view (PulseRun.advance m (drive a))).
      { rewrite <-PhysicalState.next,V. symmetry;exact L. }
      change (map snd (Closed.history b (drive a::stream xs p))=observe (project b)::expect a::map expect xs).
      rewrite Closed.head. cbn [map snd]. rewrite (IH _ _ K J (proj2 G)),J,(proj1 G).
      reflexivity.
  Qed.
  Definition checked xs:=match xs with
    | a::_=>reset a && verify BankArray.blank xs | []=>false end.
  Lemma tail c q a ps:tl (GateDialogue.history c q (a::ps))=
    GateDialogue.history c (Sequential.tick c q a) ps.
  Proof. reflexivity. Qed.
  Local Notation net:=PowerModel.circuit.
  Theorem powered xs:checked xs=true -> forall q p,
    samples (GateDialogue.history net q (stream xs p))=map expect xs.
  Proof.
    destruct xs as [|a xs];[discriminate|].
    cbn [checked verify]. rewrite !andb_true_iff,equal,PulseRun.pin.
    intros [R [O T]] q p.
    assert (E:Bits.single (drive a RstN)=false) by (unfold drive;now rewrite R).
    assert (Z:sampled (drive a) RstN=0) by (unfold sampled,drive;now rewrite R).
    destruct (PulseRun.next _ (drive a) BankArray.size) as [A V].
    rewrite (PhysicalState.reset _ _ Z) in V.
    assert (J:project Sequential.cleared=BankArray.view (PulseRun.advance BankArray.blank (drive a))).
    { rewrite GateDialogue.cold,V. reflexivity. }
    change (map snd (tl (GateDialogue.history net q (drive a::stream xs p)))=expect a::map expect xs).
    rewrite tail,(GateDialogue.reset _ _ _ _ Routed.ground PowerInstance.edge E),
      (history _ _ _ _ A J T),J,O. reflexivity.
  Qed.
  Definition covers b R xs:=forall q p,
    (exists h u,MacroRun.interval b R q (stream xs p) h u) /\
    forall h u,MacroRun.interval b R q (stream xs p) h u -> samples h=map expect xs.
  Theorem metal b R xs:RouteScene.read b -> Connectivity.interpretation R ->
    checked xs=true -> covers b R xs.
  Proof.
    intros B H X q p. split.
    - exists (GateDialogue.history net q (stream xs p)),(CutState.after q (stream xs p)).
      apply (proj2 (MacroRun.exact_interval _ _ B H _ _ _ _)).
      split;[reflexivity|intro;reflexivity].
    - intros h u P.
      rewrite (proj1 (proj1 (MacroRun.exact_interval _ _ B H _ _ _ _) P)). exact (powered _ X _ _).
  Qed.

  (* Reproduce the fetch monitor from test/replay.v. The flags for
     a transfer come from the preceding post-edge pin sample. *)
  Record monitor:=Watch {flags:N; fetching:bool; seen:N}.
  Definition sample s a:=
    let current:=Watch (N.land (ctl a) 252) in
    if reset a then current false (seen s) else
    if N.testbit (ctl a) 0 && N.testbit (flags s) 2 then
      if N.testbit (flags s) 3 then current (N.testbit (flags s) 7) (seen s)
      else if fetching s && N.testbit (flags s) 4 then
        current true (N.setbit (seen s) (rx a))
      else current (fetching s) (seen s)
    else current (fetching s) (seen s).
  Definition mask xs:=seen (fold_left sample xs (Watch 0 false 0)).
  Definition coverage xs:=let word:=mask xs in
    forallb (fun x=>Bool.eqb (N.testbit word x) (Choice.admitted_byte x)) Choice.all.
  Lemma opcodes xs:coverage xs=true ->
    forall x,x<256 -> N.testbit (mask xs) x=Choice.recognized (Choice.classify x).
  Proof.
    unfold coverage. rewrite forallb_forall. intros K x L.
    rewrite Choice.precise by exact L. exact (proj1 (Bool.eqb_true_iff _ _) (K x (Choice.covered _ L))).
  Qed.
End BoardReplay.
