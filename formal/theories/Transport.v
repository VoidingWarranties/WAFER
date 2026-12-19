(* SPDX-License-Identifier: Apache-2.0 *)
(* Adding a mailbox does not change a successful transaction or a
   non-transport halt, including a stack-capacity report. *)
From Sable Require Export PortExtension.
From Coq Require Import List Bool NArith Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module Transport.
  Local Open Scope N_scope.
  Local Opaque tick observe.
  Module E:=PortExtension.
  Section Ports.
    Context {M M':Type} (io:port M) (dev:port M') (pack:M->M').
    Lemma live n m l s z :
      Closed.run io n m l s=Some z -> Closed.status z<>10 -> E.live s.
    Proof.
      destruct n;[discriminate|]. intros D G H K.
      cbn [Closed.run] in D. rewrite (BusStep.status _ H),K in D.
      destruct l as [| | |[|] |];cbn [respond] in D;try discriminate.
      inversion D. subst. now apply G.
    Qed.
    Lemma stop m l w n :
      respond io m l w=Some (Stop n) ->
      respond dev (pack m) l w=Some (Stop n).
    Proof.
      destruct w as [[x f] oe]. unfold respond.
      destruct ((oe =? 252) && (x <? 256));[|discriminate].
      destruct l as [|h flag p|q|[|a bs]|q p];cbv zeta.
      - unfold ack. repeat match goal with |- context [if ?e then _ else _] => destruct e;try discriminate end;intro E;inversion E;subst;reflexivity.
      - destruct (f =? 4);[unfold ack|discriminate]. match goal with |- context[if ?e then _ else _] => destruct e end;discriminate.
      - destruct (_ && _);[|discriminate]. unfold begin_read.
        destruct (read io m q) as [[t v]|];[destruct (Wire.le (size q) v)|];discriminate.
      - discriminate.
      - destruct (_ && _);discriminate.
      - destruct (f =? 4);[|discriminate]. unfold put_byte. cbv zeta.
        match goal with |- context[if ?e then _ else _] => destruct e end;[destruct (write io m q _)|];discriminate.
    Qed.

    Definition embed (z:Closed.result M) :=
      Closed.Result (pack (Closed.state z)) (Closed.status z) (Closed.log z) (Closed.clocks z).
    Theorem terminal n m l s z :
      E.extends io dev pack ->
      Closed.run io n m l s=Some z -> Closed.status z<>10 ->
      Closed.run dev n (pack m) l s=Some (embed z).
    Proof.
      intro X. revert m l s z. induction n as [|n IH];intros m l s z D H;[discriminate|].
      cbn [Closed.run] in *. destruct (_ && _) eqn:V;[discriminate|].
      destruct (respond io m l (observe s)) as [[r|b c t m' es]|] eqn:A;[| |discriminate].
      - injection D as <-. now rewrite (stop _ _ _ _ A).
      - destruct (Closed.run io n m' t (tick s (Cycle.pads b c))) as [w|] eqn:K;[|discriminate].
        injection D as <-. destruct (E.preserves _ _ _ _ _ _ _ _ _ _ _ X A) as [P|[B0 G]].
        + rewrite P,(IH _ _ _ _ K H). reflexivity.
        + subst c. rewrite B0 in V. apply negb_false_iff,Closed.active_ok in V.
          destruct (fault s (Cycle.pads b 3) V eq_refl eq_refl eq_refl) as [U Y].
          exfalso. exact (live _ _ _ _ _ K H U Y).
    Qed.
    Theorem prefix n m l s z k es m' t u :
      E.extends io dev pack ->
      Closed.run io n m l s=Some z -> Closed.status z<>10 -> (k<n)%nat ->
      Path.moves io m l s k es m' t u ->
      Path.moves dev (pack m) l s k es (pack m') t u.
    Proof.
      intros X D H L T0. replace n with (k+(n-k))%nat in D by lia.
      rewrite (Path.run _ _ _ _ _ _ _ _ _ T0) in D.
      destruct (Closed.run io _ _ _ _) as [w|] eqn:W0;[|discriminate].
      injection D as <-. exact (proj2 (E.lift _ _ _ _ _ _ _ _ _ _ _ X T0 (live _ _ _ _ _ W0 H))).
    Qed.
  End Ports.
End Transport.
