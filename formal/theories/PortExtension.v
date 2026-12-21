(* SPDX-License-Identifier: Apache-2.0 *)
(* Extend a partial device with new services, e.g. a host mailbox.
   Every prefix ending away from an external fault can be reused even
   when the new device state contains additional private information. *)
From WAFER Require Export Launch.
From Coq Require Import List Bool NArith Lia.
Import ListNotations Mirror Words PhysicalState Peripheral Machine.
Module PortExtension.
  Local Open Scope N_scope.
  Local Opaque tick observe.
  Definition live (s:file) := s State=number Halt -> s Status<>10.
  Lemma stopped {M} (io:port M) m l s b c l' m' es :
    respond io m l (observe s)=Some (Drive b c l' m' es) -> s State<>number Halt.
  Proof.
    intros D H. rewrite (BusStep.status _ H) in D. unfold respond in D.
    destruct (s Status <? 256),(s Status =? 0) eqn:E,l;try discriminate;
      repeat match goal with
      | A:context[if ?e then _ else _] |- _=>destruct e eqn:? in A;try discriminate
      | A:context[match ?xs with []=> _ | _::_=> _ end] |- _=>destruct xs;discriminate
      end.
  Qed.
  Section Device.
    Context {M M':Type} (io:port M) (dev:port M') (pack:M->M').
    Record extends : Prop := {
      reads:forall m q t v,read io m q=Some (t,v) -> read dev (pack m) q=Some (pack t,v);
      writes:forall m q v t,write io m q v=Some t -> write dev (pack m) q v=Some (pack t)
    }.
    Lemma preserves m l w b c l' m' es :
      extends -> respond io m l w=Some (Drive b c l' m' es) ->
      respond dev (pack m) l w=Some (Drive b c l' (pack m') es) \/
      (enabled w=true /\ c=3).
    Proof.
      intros [R W]. destruct w as [[x f] oe]. unfold respond.
      destruct ((oe =? 252) && (x <? 256));[|discriminate].
      destruct l as [|h flag p|q|[|a bs]|q p];cbv zeta.
      - unfold ack. repeat match goal with
        | |- context [if ?e then _ else _] => destruct e;try discriminate
        end;intro E;inversion E;subst;left;reflexivity.
      - destruct (f =? 4);[|discriminate]. unfold ack.
        match goal with |- context [if ?e then _ else _] => destruct e end;intro E;inversion E;subst;left;reflexivity.
      - destruct ((f =? 20) && (x =? 0)) eqn:E;[|discriminate].
        unfold begin_read. destruct (read io m q) as [[t v]|] eqn:G.
        + rewrite (R _ _ _ _ G). destruct (Wire.le (size q) v);[discriminate|].
          intro D. inversion D;subst;left;reflexivity.
        + unfold failed. intro D. inversion D. destruct (proj1 (andb_true_iff _ _) E) as [A _].
          apply N.eqb_eq in A;subst. right;split;reflexivity.
      - discriminate.
      - destruct ((f =? 20) && (x =? 0));[|discriminate]. intro E. inversion E;subst;left;reflexivity.
      - destruct (f =? 4) eqn:E;[|discriminate]. unfold put_byte,ack. cbv zeta.
        match goal with |- context [if ?e then _ else _] => destruct e end;[|intro D;inversion D;subst;left;reflexivity].
        match goal with |- context [write io m q ?v] => destruct (write io m q v) as [t|] eqn:G end.
        + rewrite (W _ _ _ _ G). intro D. inversion D;subst;left;reflexivity.
        + unfold failed. intro D. inversion D. apply N.eqb_eq in E;subst. right;split;reflexivity.
    Qed.

    Theorem lift m l s n es m' l' t :
      extends -> Path.moves io m l s n es m' l' t -> live t ->
      live s /\ Path.moves dev (pack m) l s n es (pack m') l' t.
    Proof.
      intros X T. induction T;intro Y0.
      - exact (conj Y0 Path.empty).
      - split;[intros G;exact (False_rect _ (stopped _ _ _ _ _ _ _ _ _ H0 G))|].
        destruct (preserves _ _ _ _ _ _ _ _ X H0) as [D|[E B0]].
        + exact (Path.edge _ _ _ _ _ _ _ _ _ _ H D H1).
        + rewrite E in H. apply Bool.negb_false_iff in H.
          subst c. subst s'. destruct (fault s (Cycle.pads b 3)
            (Closed.active_ok _ H) eq_refl eq_refl eq_refl) as [U V].
          exfalso. exact (Y0 U V).
      - destruct (IHT2 Y0) as [G B0]. destruct (IHT1 G) as [V A].
        exact (conj V (Path.compose A B0)).
    Qed.
  End Device.
End PortExtension.
