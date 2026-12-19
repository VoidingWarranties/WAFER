(* SPDX-License-Identifier: Apache-2.0 *)
(* The complete CPU result transfers between devices which agree on
   successful transactions in the observed log. The states may have
   different types and values. No cycle or event is erased. *)
From Sable Require Export Closed.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Peripheral.
Module Correspondence.
  Local Open Scope N_scope.
  Section Relation.
    Context {M T:Type} (io:port M) (other:port T) (R:M->T->Prop) (ok:event->bool).
    Record supports : Prop:={
      reads:forall m s q u v,R m s -> ok (Read q v)=true -> read io m q=Some (u,v) ->
        exists t,read other s q=Some (t,v) /\ R u t;
      writes:forall m s q v u,R m s -> ok (Write q v)=true -> write io m q v=Some u ->
        exists t,write other s q v=Some t /\ R u t;
      faults:forall q,ok (Failed q)=false
    }.
    Lemma reply m s l w b c l' m' es :
      supports -> R m s -> respond io m l w=Some (Drive b c l' m' es) ->
      forallb ok es=true -> exists s',respond other s l w=Some (Drive b c l' s' es) /\ R m' s'.
    Proof.
      intros [A B F] H. destruct w as [[x f] oe]. unfold respond.
      destruct ((oe=?252) && (x<?256));[|discriminate].
      destruct l as [|h flag p|q|[|a bs]|q p];cbv zeta.
      - unfold ack. repeat match goal with
        | |- context [if ?e then _ else _] =>destruct e;try discriminate end;
        intro E;inversion E;subst;intros;exists s;auto.
      - destruct (f=?4);[|discriminate]. unfold ack.
        match goal with |- context [if ?e then _ else _]=>destruct e end;
        intro E;inversion E;subst;intros;exists s;auto.
      - destruct ((f=?20) && (x=?0));[|discriminate].
        unfold begin_read,failed. destruct (read io m q) as [[u v]|] eqn:J.
        + destruct (Wire.le (size q) v) eqn:P;[discriminate|].
          intro E. injection E as <- <- <- <- <-. cbn [forallb]. rewrite andb_true_r. intro K.
          destruct (A _ _ _ _ _ H K J) as [t [Q G]]. rewrite Q,P. now exists t.
        + intro E. inversion E;subst. cbn [forallb]. rewrite F. discriminate.
      - discriminate.
      - destruct ((f=?20) && (x=?0));[|discriminate]. intro E. inversion E;subst;intros;exists s;auto.
      - destruct (f=?4);[|discriminate]. unfold put_byte,ack,failed. cbv zeta.
        match goal with |- context [if ?e then _ else _]=>destruct e end;
          [|intro E;inversion E;subst;intros;exists s;auto].
        match goal with |-context [write io m q ?v]=>destruct (write io m q v) as [u|] eqn:J end.
        + intro E. injection E as <- <- <- <- <-. cbn [forallb]. rewrite andb_true_r. intro K.
          destruct (B _ _ _ _ _ H K J) as [t [Q G]]. rewrite Q. now exists t.
        + intro E. inversion E;subst. cbn [forallb]. rewrite F. discriminate.
    Qed.
    Lemma stopped m s l w k:
      respond io m l w=Some (Stop k) -> respond other s l w=Some (Stop k).
    Proof.
      destruct w as [[b f] o]. unfold respond. destruct (_ && _); [|discriminate].
      destruct l as [|h flag p|q|[|a bs]|q p];cbv zeta;
        unfold ack,failed,begin_read,put_byte;cbv zeta;
        repeat match goal with
        | |- context [if ?t then _ else _] =>destruct t;try discriminate
        | |- context [match read io _ _ with _=>_ end]=>destruct (read io m q) as [[u v]|];try discriminate
        | |- context [match write io _ _ _ with _=>_ end]=>destruct (write io m q _);try discriminate
        | |- context [match Wire.le _ ?v with _=>_ end]=>destruct (Wire.le _ v);try discriminate
        end;intro E;inversion E;reflexivity.
    Qed.
    Local Opaque respond PhysicalState.tick PhysicalState.observe.
    Definition same (z:Closed.result M) (t:Closed.result T):=
      R (Closed.state z) (Closed.state t) /\ Closed.status z=Closed.status t /\
        Closed.log z=Closed.log t /\ Closed.clocks z=Closed.clocks t.
    Theorem trace: supports -> forall k m s l f z,
      R m s -> Closed.run io k m l f=Some z -> forallb ok (Closed.log z)=true ->
      exists t,Closed.run other k s l f=Some t /\ same z t.
    Proof.
      intro X. induction k as [|k IH];intros m s l f z H E;[discriminate|].
      cbn [Closed.run] in *. destruct (_ && _);[discriminate|].
      destruct (respond io m l _) as [[n|a c u v es]|] eqn:J;[| |discriminate].
      - injection E as <-. rewrite (stopped _ s _ _ _ J).
        intros. exists (Closed.finish s n). now repeat split.
      - destruct (Closed.run io k v u _) as [z'|] eqn:U;[|discriminate].
        injection E as <-. cbn [Closed.prefix Closed.log].
        rewrite forallb_app,andb_true_iff. intros [A B].
        destruct (reply _ _ _ _ _ _ _ _ _ X H J A) as [r [Q K]]. rewrite Q.
        destruct (IH _ _ _ _ _ K U B) as [t [V [R0 [C [L N]]]]]. rewrite V.
        exists (Closed.prefix es t). split;[reflexivity|].
        unfold same. cbn [Closed.prefix Closed.state Closed.status Closed.log Closed.clocks].
        now rewrite C,L,N.
    Qed.
  End Relation.
End Correspondence.
