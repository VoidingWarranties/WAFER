(* SPDX-License-Identifier: Apache-2.0 *)
(* Non-vacuous finite segments. Every nonempty edge includes an
   acknowledgement or internal clock, and the concrete core tick. *)
From WAFER Require Export BusStep.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module Path.
  Local Open Scope N_scope.
  Section Trace.
    Context {M:Type} (io:port M).
    Inductive moves : M -> link -> file -> nat -> list event -> M -> link -> file -> Prop :=
    | empty m l s : moves m l s 0 [] m l s
    | edge m l s b c m' l' s' es :
        (enabled (observe s) && negb (Closed.valid s)) = false ->
        respond io m l (observe s) = Some (Drive b c l' m' es) ->
        tick s (Cycle.pads b c) = s' ->
        moves m l s 1 es m' l' s'
    | compose m l s n es m' l' s' n' es' m'' l'' s'' :
        moves m l s n es m' l' s' ->
        moves m' l' s' n' es' m'' l'' s'' ->
        moves m l s (n+n') (es++es') m'' l'' s''.
    Definition add cost es (z:Closed.result M) :=
      Closed.Result (Closed.state z) (Closed.status z)
        (es++Closed.log z) (cost+Closed.clocks z).
    Local Opaque tick observe respond.
    Lemma run m l s n es m' l' s' :
      moves m l s n es m' l' s' -> forall k,
      Closed.run io (n+k)%nat m l s =
      option_map (add n es) (Closed.run io k m' l' s').
    Proof.
      intro T. induction T;intro k.
      - cbn [Nat.add]. destruct (Closed.run _ _ _ _ _) as [[u v es j]|];reflexivity.
      - cbn [Nat.add Closed.run]. now rewrite H,H0,H1.
      - rewrite <-Nat.add_assoc,IHT1,IHT2.
        destruct (Closed.run _ _ _ _ _) as [[u v fs j]|];[|reflexivity].
        unfold add. cbn [option_map Closed.log Closed.state Closed.clocks Closed.status].
        now rewrite app_assoc,Nat.add_assoc.
    Qed.
    Theorem completes m l s n es m' l' s' k z :
      moves m l s n es m' l' s' ->
      Closed.run io k m' l' s' = Some z ->
      Closed.run io (n+k)%nat m l s = Some (add n es z).
    Proof. intros A B. now rewrite (run _ _ _ _ _ _ _ _ A),B. Qed.
    Lemma internal m s t :
      Cycle.bus (s State) = false -> s State <> number Halt -> tick s Closed.idle = t ->
      moves m Idle s 1 [] m Idle t.
    Proof.
      intros B H T. eapply edge with (b:=0) (c:=0); [| |exact T];
        rewrite (BusStep.idle s B H);reflexivity.
    Qed.
    Lemma ready m l s b t l' m' es :
      active s -> respond io m l (observe s) = Some (Drive b 1 l' m' es) ->
      BusStep.accept s b = t -> moves m l s 1 es m' l' t.
    Proof.
      intros [[N D] B] R T. eapply edge with (b:=b) (c:=1);[|exact R|exact T].
      unfold Closed.valid. rewrite B,N,D. now destruct (enabled _).
    Qed.
    Lemma device_fault m l s b m' q :
      active s -> respond io m l (observe s) = Some (Drive b 3 Idle m' [Failed q]) ->
      exists t, moves m l s 1 [Failed q] m' Idle t /\
                t State = number Halt /\ t Status = 10.
    Proof.
      intros A R. exists (tick s (Cycle.pads b 3)). split.
      - eapply edge;[|exact R|reflexivity]. destruct A as [[N D] B].
        unfold Closed.valid. rewrite B,N,D. now destruct (enabled _).
      - apply fault;auto;reflexivity.
    Qed.
  End Trace.
  Arguments empty {M io m l s}.
  Arguments compose {M io m l s n es m' l' s' n' es' m'' l'' s''}.
  Arguments ready {M io m l s} b {t l' m' es}.
  Arguments internal {M io m s t}.
End Path.
