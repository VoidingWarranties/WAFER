(* SPDX-License-Identifier: Apache-2.0 *)
(* Bounds are preserved at every accepted beat, including after a grow
   followed by a trap. A mailbox service must also supply legal bounds.
   An executable filter on replies enforces exactly this condition. *)
From Sable Require Export External.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Peripheral.
Module BoundedPort.
  Local Open Scope N_scope.
  Definition bounded m := exists n max,Launch.bounds m n max.
  Definition valid m :=
    match Snapshot.get m 0 1 with
    | Some w=>(w mod 2^32<=?w/2^32) && (w/2^32<=?65536)
    | None=>false end.
  Theorem accepts m : valid m=true <-> bounded m.
  Proof.
    unfold valid,bounded,Launch.bounds,Records.pair. split.
    - destruct (Snapshot.get m 0 1) as [w|] eqn:E; [|discriminate].
      rewrite andb_true_iff,!N.leb_le. intros [L T]. exists (w mod 2^32),(w/2^32).
      split;[exact L|]. split;[exact T|]. f_equal. rewrite N.mul_comm. now apply N.div_mod.
    - intros [n [top [L [T E]]]]. rewrite E.
      replace ((top*2^32+n)/2^32) with top by (apply N.div_unique with n;lia).
      replace ((top*2^32+n) mod 2^32) with n by (apply N.mod_unique with top;lia).
      now rewrite andb_true_iff,!N.leb_le.
  Qed.
  Lemma same m out : bounded m -> Snapshot.get out 0 1=Snapshot.get m 0 1 -> bounded out.
  Proof. rewrite <-!accepts. unfold valid. intro V. now intros ->. Qed.
  Lemma change mut m q v out :
    bounded m -> Snapshot.change mut m q v=Some out -> bounded out.
  Proof.
    intro K. destruct q as [r a n f]. unfold Snapshot.change.
    cbn [region address size].
    destruct r as [|[[[u|u|]|[u|u|]|]|[[u|u|]|[u|u|]|]|]];try discriminate;
      match goal with |- context [if ?c then _ else _]=>destruct c eqn:X;[|discriminate] end;
      intro E;injection E as <-.
    all: try (eapply same;[exact K|apply Snapshot.distinct;lia]).
    all: try (eapply same;[exact K|apply Snapshot.untouched;lia]).
    rewrite !andb_true_iff,!N.leb_le in X.
    destruct K as [k [top [L [T U]]]].
    assert (Y:Snapshot.limit m=top).
    { unfold Snapshot.limit,Snapshot.page_info,Snapshot.data. rewrite U.
      unfold Records.pair. symmetry. apply N.div_unique with k;lia. }
    exists v,(Snapshot.limit m). split;[lia|]. split;[lia|apply Snapshot.written].
  Qed.
  Section Invariant.
    Context {M:Type} (dev:port M) (P:M->Prop).
    Record invariant : Prop := {
      fetch:forall s q u v,P s -> read dev s q=Some (u,v) -> P u;
      commit:forall s q v u,P s -> write dev s q v=Some u -> P u
    }.
    Lemma preserves s l w a c r t fs :
      invariant -> P s -> respond dev s l w=Some (Drive a c r t fs) -> P t.
    Proof.
      intros [R W] K. destruct w as [[x f] oe]. unfold respond.
      destruct ((oe=?252) && (x<?256));[|discriminate].
      destruct l as [|h flag p|q|[|b bs]|q p];cbv zeta.
      - unfold ack. repeat match goal with |- context [if ?u then _ else _]=>destruct u;try discriminate end;
          intro E;inversion E;subst;assumption.
      - destruct (f=?4);[|discriminate]. unfold ack.
        match goal with |- context [if ?b then _ else _]=>destruct b end;
          intro E;inversion E;subst;assumption.
      - destruct ((f=?20) && (x=?0));[|discriminate]. unfold begin_read,failed.
        destruct (read dev s q) as [[u y]|] eqn:Y;
          [destruct (Wire.le (size q) y);[discriminate|]|];intro E;inversion E;subst;
          [eapply R;[exact K|exact Y]|exact K].
      - discriminate.
      - destruct ((f=?20) && (x=?0));[|discriminate]. intro E;inversion E;subst;assumption.
      - destruct (f=?4);[|discriminate]. unfold put_byte,ack,failed. cbv zeta.
        match goal with |- context [if ?b then _ else _]=>destruct b end;
          [|intro E;inversion E;subst;assumption].
        match goal with |-context [write ?io ?m ?q ?v]=>destruct (write io m q v) eqn:D end;
          intro E;inversion E;subst;[eapply W;[exact K|exact D]|exact K].
    Qed.
    Lemma complete s l trace z :
      invariant -> P s -> Closed.conversation dev s l trace z -> P (Closed.state z).
    Proof.
      intros R K Q. induction Q;[exact K|apply IHQ|now apply IHQ].
      eapply preserves; eassumption.
    Qed.
  End Invariant.
  Lemma local rom mut : invariant (Snapshot.closed rom mut) bounded.
  Proof.
    constructor.
    - intros s q u v K. cbn [Snapshot.closed read].
      destruct (Snapshot.fetch _ _ _) eqn:Y;[|discriminate]. intro E. inversion E;subst;assumption.
    - intros s q v u K E. exact (change _ _ _ _ _ K E).
  Qed.
  Definition monitor {X} (run:Mailbox.handler X) : Mailbox.handler X :=
    fun x m i a b=>match run x m i a b with
    | Some (y,t,v)=>if valid t then Some (y,t,v) else None
    | None=>None end.
  Theorem hosted {X} rom mut (run:Mailbox.handler X) :
    invariant (Mailbox.external rom mut (monitor run)) (fun s=>bounded (snd s)).
  Proof.
    constructor.
    - intros [x m] q [y u] v K. cbn [Mailbox.external read fst snd Snapshot.closed].
      destruct (Snapshot.fetch _ _ _) eqn:Y;[|discriminate]. intro E. inversion E;subst;assumption.
    - intros [x m] q v [y u] K. cbn [Mailbox.external write fst snd Snapshot.closed].
      destruct (Snapshot.change mut m q v) as [t|] eqn:V.
      + intro E. inversion E;subst. eapply change;[exact K|exact V].
      + unfold Mailbox.service,monitor. destruct (_ && _);[|discriminate].
        destruct (run _ _ _ _ _) as [[[w t] b]|];[|discriminate].
        destruct (valid t) eqn:B; [|discriminate]. intro E;inversion E;subst.
        apply (same t);[now apply accepts|apply Snapshot.distinct;lia].
  Qed.
  Theorem transparent {hf} (h:Wasm.host.host hf) p run trap :
    External.contract h p run trap -> External.contract h p (monitor run) trap.
  Proof.
    intros C x m st i fp args addr r fn T O J K A.
    specialize (C x m st i fp args addr r fn T O J K A).
    unfold monitor. destruct (run x m i fp _) as [[[y u] v]|]; [|exact C].
    assert (B:bounded u).
    { destruct C as [st' [a [n [top [_ [_ [_ [H _]]]]]]]]. now exists n,top. }
    now rewrite (proj2 (accepts _) B).
  Qed.
  Lemma before {hf} imports p s m args addr r :
    @Initial.ready hf imports p s m args addr r -> bounded m.
  Proof. intros [_ _ _ [i [k [n [top [ts [es [[_ _ _ H] _]]]]]]]]. now exists n,top. Qed.
End BoundedPort.
