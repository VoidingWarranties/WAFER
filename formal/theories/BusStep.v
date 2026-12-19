(* SPDX-License-Identifier: Apache-2.0 *)
(* One accepted beat. The four working fields are the only changes in a
   well-formed transaction. Observation wires are sampled independently. *)
From Sable Require Export Snapshot Addresses.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror Words PhysicalState.
Module BusStep.
  Local Open Scope N_scope.
  Definition fields (s:file) phase addr v k r :=
    match r with
    | State => phase | Address => addr | Data => v | Step => k
    | _ => s r
    end.
  Definition stage s st a v k := clear (fields s st a v k).
  Lemma at_stage s st a v k r :
    stage s st a v k r = if observation r then 0 else fields s st a v k r.
  Proof. apply read_clear. Qed.
  Lemma nested s st a v k st' a' v' k' :
    stage (stage s st a v k) st' a' v' k' = stage s st' a' v' k'.
  Proof.
    apply same. intros r O. destruct r;try discriminate;reflexivity.
  Qed.
  Lemma normal s st a v k : Cycle.normal s -> Cycle.normal (stage s st a v k).
  Proof. intro N. exact N. Qed.
  Definition hstep : patch.
  Proof.
    let e := eval unfold Logic.Bus.advance, Logic.when_ in Logic.Bus.advance in
    lazymatch e with either _ (either _ _ (either _ ?a _)) _ => exact a end.
  Defined.
  Definition astep : patch.
  Proof.
    let e := eval unfold Logic.Bus.advance, Logic.when_ in Logic.Bus.advance in
    lazymatch e with either _ (either _ _ (either _ _ (either _ ?a _))) _ => exact a end.
  Defined.
  Definition dstep : patch.
  Proof.
    let e := eval unfold Logic.Bus.advance, Logic.when_ in Logic.Bus.advance in
    lazymatch e with either _ (either _ _ (either _ _ (either _ _ ?a))) _ => exact a end.
  Defined.
  Definition accept s b := tick s (Cycle.pads b 1).
  Lemma phase s p ph :
    truth (compute (Logic.in_state ph) s p) = (s State =? number ph).
  Proof.
    change (truth (flag (s State =? clip 7 (number ph))) = (s State =? number ph)).
    rewrite truth_flag. destruct ph;reflexivity.
  Qed.
  Lemma select s b r : active s -> observation r = false ->
    Clock.next s (sampled (Cycle.pads b 1)) r = Cycle.clear_done r
      (run (if s State =? 6 then hstep else if s State =? 7 then astep else dstep)
           s (sampled (Cycle.pads b 1)) r (s r)).
  Proof.
    intros A O. rewrite (communicating _ _ _ A (Cycle.button _ _) O).
    unfold Logic.Bus.advance,Logic.when_. rewrite !Cycle.if_run.
    change (truth (compute Logic.Bus.ready s (sampled (Cycle.pads b 1)))) with true.
    change (truth (compute Logic.Bus.failed s (sampled (Cycle.pads b 1)))) with false.
    rewrite !phase. change (number Head) with 6. change (number Addr) with 7.
    destruct (s State =? 6),(s State =? 7);reflexivity.
  Qed.
  Theorem head s b :
    Cycle.normal s -> s State = number Head ->
    accept s b = stage s (number Addr) (s Address) (s Data) 0.
  Proof.
    intros N H. assert (A:active s) by (split;[exact N|now rewrite H]).
    apply same. intros r O. rewrite (select _ b r A O),H.
    destruct r;try reflexivity. symmetry. exact (proj2 N).
  Qed.

  Lemma shift a n :
    a < 256 * modulus n -> field 8 n a = a/256.
  Proof.
    intro A. change ((a/256) mod modulus n = a/256).
    apply N.mod_small. now apply N.Div0.div_lt_upper_bound.
  Qed.
  Theorem address s b :
    Cycle.normal s -> s State = number Addr -> s Address < 2^32 ->
    accept s b =
    stage s (if s Step =? 3 then number Payload else number Addr)
          (s Address/256) (s Data) (if s Step =? 3 then 0 else clip 3 (s Step+1)).
  Proof.
    intros N H L. assert (A:active s) by (split;[exact N|now rewrite H]).
    apply same. intros r O. rewrite (select _ b r A O),H.
    change (number Addr =? 6) with false. change (number Addr =? 7) with true.
    cbn [astep Logic.seqp fold_right].
    rewrite !Cycle.both_run,Cycle.if_run.
    change (truth (compute (Logic.is Logic.Bus.step 3) s (sampled (Cycle.pads b 1))))
      with (truth (flag (s Step =? 3))). rewrite truth_flag.
    destruct (s Step =? 3);destruct r;try reflexivity;
      try (symmetry;exact (proj2 N));try exact H;apply (shift (s Address) 24 L).
  Qed.

  Lemma reading s p :
    s State = number Payload ->
    truth (compute Logic.Bus.reading s p) = negb (bit 7 (s Header)).
  Proof.
    intro H. unfold bit.
    change (truth (N.land (flag (s State =? number Payload)) (1-field 7 1 (s Header))) =
      negb (truth (field 7 1 (s Header)))).
    rewrite H,N.eqb_refl.
    pose proof (Addresses.bound 1 (s Header / modulus 7)) as B.
    change (field 7 1 (s Header) < 2) in B.
    destruct (field 7 1 (s Header)) as [|[q|q|]];try reflexivity;lia.
  Qed.
  Lemma or a b : truth (N.lor a b) = (truth a || truth b).
  Proof.
    unfold truth. rewrite <-negb_andb. f_equal. apply Bool.eq_true_iff_eq.
    rewrite andb_true_iff,!N.eqb_eq. apply N.lor_eq_0_iff.
  Qed.
  Definition destination (s:file) :=
    if s Step =? field 4 3 (s Header) then
       if bit 7 (s Header) || (s Step =? 7) then s Resume else number Pad
    else number Payload.
  Definition moved (s:file) b :=
    (if bit 7 (s Header) then 0 else b)*modulus 56+s Data/256.
  Lemma move s b : s State = number Payload -> s Data < 2^64 -> b < 256 ->
    compute (cat (mux Logic.Bus.reading (pin UI) (lit 8 0)) (cut 8 56 Logic.x))
      s (sampled (Cycle.pads b 1)) = moved s b.
  Proof.
    intros H L B. unfold moved.
    change ((if truth (compute Logic.Bus.reading s (sampled (Cycle.pads b 1))) then
        sampled (Cycle.pads b 1) UI else 0)*modulus 56+field 8 56 (s Data) =
        (if bit 7 (s Header) then 0 else b)*modulus 56+s Data/256).
    rewrite (reading _ _ H),Cycle.data_pin by exact B.
    rewrite (shift (s Data) 56 L). now destruct (bit _ _).
  Qed.
  Theorem payload s b :
    Cycle.normal s -> s State = number Payload -> s Data < 2^64 -> b < 256 ->
    accept s b = stage s (destination s) (s Address) (moved s b) (clip 3 (s Step+1)).
  Proof.
    intros N H L B. assert (A:active s) by (split;[exact N|now rewrite H]).
    apply same. intros r O. rewrite (select _ b r A O),H.
    change (number Payload =? 6) with false. change (number Payload =? 7) with false.
    cbn [dstep Logic.seqp fold_right]. rewrite !Cycle.both_run,Cycle.if_run.
    change (truth (compute (eqs Logic.Bus.step (cut 4 3 Logic.Bus.header)) s
      (sampled (Cycle.pads b 1)))) with (truth (flag (s Step =? field 4 3 (s Header)))).
    rewrite truth_flag. unfold destination.
    destruct (s Step =? field 4 3 (s Header));destruct r;try reflexivity;
      try (symmetry;exact (proj2 N));try exact H;try exact (move s b H L B).
    change ((if truth (N.lor (field 7 1 (s Header)) (flag (s Step =? 7)))
        then s Resume else number Pad) =
        (if bit 7 (s Header) || (s Step =? 7) then s Resume else number Pad)).
    now rewrite or,truth_flag.
  Qed.

  Theorem align s :
    Cycle.normal s -> s State = number Pad -> s Data < 2^64 ->
    tick s Closed.idle =
      stage s (if s Step =? 7 then s Resume else number Pad) (s Address) (s Data/256)
        (clip 3 (s Step+1)).
  Proof.
    intros N H L. assert (K:s State <> 17) by (rewrite H;discriminate).
    apply same. intros r O.
    rewrite (Cycle.run_idle s (sampled Closed.idle) r N K eq_refl O),Cycle.engine_case,H.
    change (run (if Cycle.bus (number Pad) then Logic.Bus.advance
                 else Cycle.controller (number Pad)) s (sampled Closed.idle) r (s r))
      with (run Logic.Bus.align s (sampled Closed.idle) r (s r)).
    unfold Logic.Bus.align,Logic.seqp,Logic.when_. cbn [fold_right]. rewrite !Cycle.both_run,Cycle.if_run.
    change (truth (compute (Logic.is Logic.Bus.step 7) s (sampled Closed.idle)))
      with (truth (flag (s Step =? 7))). rewrite truth_flag.
    destruct (s Step =? 7);destruct r;try reflexivity;
      try (symmetry;exact (proj2 N));try exact H;apply (shift (s Data) 56 L).
  Qed.

  Definition fetch s :=
    (field 0 4 (s Header) =? 1) && (s Resume =? number Decode).
  Lemma observe_fields s :
    let p:=no_inputs in
    let h:=compute (Logic.in_state Head) s p in
    let a:=compute (Logic.in_state Addr) s p in
    let r:=compute Logic.Bus.reading s p in
    let w:=compute (band (Logic.in_state Payload) (Logic.atbit 7 Logic.Bus.header)) s p in
    let f:=compute Logic.Bus.fetching s p in
    let v:=compute Logic.Bus.valid s p in
    let t:=compute Logic.Bus.halted s p in
    let e:=compute (band Logic.Bus.halted (Logic.nonzero (rd Status))) s p in
    observe s =
    (if truth t then s Status else if truth h then s Header
     else if truth a then field 0 8 (s Address) else if truth w then field 0 8 (s Data) else 0,
     f*128+(e*64+(t*32+(r*16+(h*8+(v*4+0))))),252).
  Proof. reflexivity. Qed.
  Lemma one v : v < 2 -> v = flag (truth v).
  Proof. destruct v as [|[p|p|]];try reflexivity;lia. Qed.
  Lemma fields_pin s :
    let k:=s State in
    let h:=k =? number Head in let a:=k =? number Addr in
    let d:=k =? number Payload in let t:=k =? number Halt in
    let r:=d && negb (bit 7 (s Header)) in let w:=d && bit 7 (s Header) in
    let f:=h && fetch s in let v:=Cycle.bus k in
    let e:=t && negb (s Status =? 0) in
    observe s =
    (if t then s Status else if h then s Header
     else if a then field 0 8 (s Address) else if w then field 0 8 (s Data) else 0,
     flag f*128+(flag e*64+(flag t*32+(flag r*16+(flag h*8+flag v*4)))),252).
  Proof.
    intros k h a d t r w f v e.
    assert (H:field 7 1 (s Header) = flag (bit 7 (s Header))).
    { apply one. exact (Addresses.bound 1 (s Header / modulus 7)). }
    assert (F:compute Logic.Bus.fetching s no_inputs = flag f).
    { change (N.land (N.land (flag h) (flag (field 0 4 (s Header) =? 1)))
        (flag (s Resume =? number Decode)) = flag f).
      unfold f,fetch. now rewrite !Addresses.and_flag,andb_assoc. }
    assert (R:compute Logic.Bus.reading s no_inputs = flag r).
    { change (N.land (flag d) (1-field 7 1 (s Header)) = flag r).
      unfold r. rewrite H. now destruct d,(bit 7 (s Header)). }
    assert (V:compute Logic.Bus.valid s no_inputs = flag v).
    { change (N.lor (flag (k =? 6)) (N.lor (flag (k =? 7))
          (N.lor (flag (k =? 8)) (flag false))) = flag (Cycle.bus k)).
      unfold Cycle.bus. now rewrite !Addresses.or_flag,orb_false_r,orb_assoc. }
    assert (E:compute (band Logic.Bus.halted (Logic.nonzero (rd Status))) s no_inputs = flag e)
      by apply Addresses.and_flag.
    assert (W:compute (band (Logic.in_state Payload) (Logic.atbit 7 Logic.Bus.header))
                      s no_inputs = flag w).
    { change (N.land (flag d) (field 7 1 (s Header))=flag w). rewrite H. apply Addresses.and_flag. }
    rewrite observe_fields. cbv zeta. rewrite F,V,E,R,W,truth_flag,N.add_0_r.
    change (compute Logic.Bus.halted s no_inputs) with (flag t).
    change (compute (Logic.in_state Head) s no_inputs) with (flag h).
    change (compute (Logic.in_state Addr) s no_inputs) with (flag a).
    now rewrite !truth_flag.
  Qed.

  Lemma head_pins s : s State = number Head ->
    observe s = (s Header, if fetch s then 140 else 12,252).
  Proof. intro S. rewrite fields_pin. cbv zeta. rewrite S. now destruct (fetch s). Qed.
  Lemma address_pins s : s State = number Addr ->
    observe s = (s Address mod 256,4,252).
  Proof.
    intro S. rewrite fields_pin. cbv zeta. rewrite S. unfold field. rewrite !N.div_1_r. reflexivity.
  Qed.
  Lemma data_pins s : s State = number Payload ->
    observe s = if bit 7 (s Header) then (s Data mod 256,4,252) else (0,20,252).
  Proof.
    intro S. rewrite fields_pin. cbv zeta. rewrite S. destruct (bit 7 (s Header)).
    - unfold field. change (modulus 0) with 1. rewrite !N.div_1_r. reflexivity.
    - reflexivity.
  Qed.
  Lemma idle s : Cycle.bus (s State) = false -> s State <> number Halt ->
    observe s = (0,0,252).
  Proof.
    rewrite fields_pin. cbv zeta. intros B X. rewrite B,(proj2 (N.eqb_neq _ _) X).
    unfold Cycle.bus in B. rewrite !orb_false_iff in B. destruct B as [[H A] P].
    change (number Head) with 6. change (number Addr) with 7. change (number Payload) with 8.
    now rewrite H,A,P.
  Qed.
  Lemma status s : s State = number Halt ->
    observe s = (s Status, if s Status =? 0 then 32 else 96,252).
  Proof. intro S. rewrite fields_pin. cbv zeta. rewrite S. now destruct (s Status =? 0). Qed.
End BusStep.
