(* SPDX-License-Identifier: Apache-2.0 *)
(* The private code and stacks have no extra records above their
   bounds. A successful operation on this store is always admitted by
   the guest firewall. No assumption on the actual address bits. *)
From WAFER Require Export HeadShape Protection BoundedPort.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Peripheral.
Module GuestAccess.
  Local Open Scope N_scope.
  Definition slot r a:=match r with
    | 0=>a<=1|2=>a<65535|3=>a<32767|_=>True end.
  Definition scoped m:=forall r a v,Snapshot.get m r a=Some v -> slot r a.
  Definition intact m:=scoped m /\ BoundedPort.bounded m.
  Lemma empty:scoped [].
  Proof. intros r a v. discriminate. Qed.
  Lemma put r a v m:slot r a -> scoped m -> scoped (Snapshot.put m r a v).
  Proof.
    intros S H i j w. destruct (N.eq_dec r i) as [<-|E],(N.eq_dec a j) as [<-|F];
      [auto|..];rewrite Snapshot.distinct by tauto;apply H.
  Qed.
  Lemma scatter m a n v:scoped m -> scoped (Snapshot.scatter m a n v).
  Proof.
    revert a v m. induction n;intros a v m H;[exact H|].
    apply IHn,put;[exact I|exact H].
  Qed.
  Lemma span m a n:BoundedPort.bounded m -> Snapshot.memory_ok m a n=true ->
    a+N.of_nat n<=2^32.
  Proof.
    intros [i [k [L [U G]]]] W. unfold Snapshot.memory_ok in W. apply N.leb_le in W.
    assert (E:Snapshot.pages m=i).
    { unfold Snapshot.pages,Snapshot.page_info,Snapshot.data. rewrite G.
      change ((k*2^32+i) mod 2^32=i). symmetry. apply N.mod_unique with k;lia. }
    rewrite E in W. lia.
  Qed.
  Lemma width wr q:HeadShape.valid wr q ->
    region q<=10 /\ Protection.width_ok (N.of_nat (size q))=true /\
    (wr=false -> region q=1 -> N.of_nat (size q)<>2).
  Proof.
    unfold HeadShape.valid,HeadShape.shape,Protection.width_ok.
    rewrite !andb_true_iff,N.leb_le. intros [[B W] H]. split;[exact B|].
    split;[exact W|]. intros D E F. rewrite D,E,F in H. discriminate.
  Qed.
  Ltac regions r :=
    let T:=fresh "R" in
    assert (T:r=0 \/ r=1 \/ r=2 \/ r=3 \/ r=4 \/ r=5 \/ r=6 \/ r=7 \/ r=8 \/ r=9 \/ r=10)
      by lia;destruct T as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]].
  Lemma accepted_read rom m q v:N.of_nat (length rom)<=2^32 -> intact m -> HeadShape.valid false q ->
    Snapshot.fetch rom m q=Some v -> Protection.allowed false false q=true.
  Proof.
    intros L [S B] U. destruct (width _ _ U) as [K [W Y]].
    destruct q as [r a n f]. unfold Snapshot.fetch,Protection.allowed. cbv zeta.
    cbn [address size region] in *. regions r.
    all: try (destruct (Nat.eqb_spec n 8) as [->|H];[|discriminate];try reflexivity).
    - intro G. apply (S 0 a) in G. apply andb_true_iff. split;[reflexivity|].
      apply N.leb_le. exact G.
    - unfold Snapshot.code_at. destruct (N.leb_spec (a+N.of_nat n) (N.of_nat (length rom)));
        [|discriminate]. intros _. cbn [negb orb andb]. rewrite !andb_true_iff,!orb_true_iff,!N.eqb_eq,N.leb_le.
      unfold Protection.width_ok in W. rewrite !orb_true_iff,!N.eqb_eq in W.
      specialize (Y eq_refl eq_refl). intuition lia.
    - intro G. apply (S 2 a) in G. apply andb_true_iff. split;[reflexivity|]. apply N.ltb_lt. exact G.
    - intro G. apply (S 3 a) in G. apply andb_true_iff. split;[reflexivity|]. apply N.ltb_lt. exact G.
    - destruct (Snapshot.memory_ok m a n) eqn:E;[|discriminate]. intros _.
      rewrite W,(proj2 (N.leb_le _ _) (span _ _ _ B E)). reflexivity.
    - destruct (Nat.eqb_spec n 4);[subst n;reflexivity|discriminate].
  Qed.
  Lemma accepted_write mut m q v out:intact m -> HeadShape.valid true q ->
    Snapshot.change mut m q v=Some out ->
    Protection.allowed false true q=true /\ intact out.
  Proof.
    intros [S B] U E. destruct (width _ _ U) as [K [W _]].
    pose proof (BoundedPort.change _ _ _ _ _ B E) as T.
    enough (A:Protection.allowed false true q=true /\ scoped out) by (unfold intact;tauto).
    destruct q as [r a n f]. unfold Snapshot.change in E. unfold Protection.allowed.
    cbv zeta in E |- *. cbn [address size region] in *. regions r;try discriminate.
    all:match type of E with (if ?c then _ else _)=_=>destruct c eqn:F;[|discriminate] end;
      injection E as <-.
    - rewrite !andb_true_iff,N.eqb_eq,Nat.eqb_eq in F. destruct F as [[[[-> ->] _] _] _].
      split;[reflexivity|]. apply put;[cbn [slot];lia|exact S].
    - rewrite andb_true_iff,Nat.eqb_eq in F. destruct F as [-> A].
      change ((a<?65535)=true) in A. split;[exact A|].
      apply put;[exact (proj1 (N.ltb_lt _ _) A)|exact S].
    - rewrite andb_true_iff,Nat.eqb_eq in F. destruct F as [-> A].
      change ((a<?32767)=true) in A. split;[exact A|].
      apply put;[exact (proj1 (N.ltb_lt _ _) A)|exact S].
    - rewrite W,(proj2 (N.leb_le _ _) (span _ _ _ B F)).
      split;[reflexivity|]. now apply scatter.
    - rewrite andb_true_iff,Nat.eqb_eq in F. destruct F as [-> _].
      split;[reflexivity|]. apply put;[exact I|exact S].
  Qed.
  Lemma commits mut m q v out:scoped m -> Snapshot.change mut m q v=Some out -> scoped out.
  Proof.
    intros S E. destruct q as [r a n f]. unfold Snapshot.change in E. cbn [region address size] in E.
    destruct r as [|[[[u|u|]|[u|u|]|]|[[u|u|]|[u|u|]|]|]];try discriminate;
      match type of E with context [if ?t then _ else _]=>destruct t eqn:Y;[|discriminate] end;
      injection E as <-;try (apply scatter;exact S);apply put;try exact S;try exact I.
    all:unfold slot;unfold Words.clip in *;rewrite !andb_true_iff in Y.
    all:first [apply N.ltb_lt;exact (proj2 Y)|rewrite N.eqb_eq in Y;lia].
  Qed.
  Section Port.
    Context {M:Type} (io:port M) (P:M->Prop).
    Record disciplined:Prop:=Disciplined {
      stable:BoundedPort.invariant io P;
      readable:forall m q u v,P m -> HeadShape.valid false q ->
        read io m q=Some (u,v) -> Protection.allowed false false q=true;
      writable:forall m q v u,P m -> HeadShape.valid true q ->
        write io m q v=Some u -> Protection.allowed false true q=true
    }.
    Hypothesis D:disciplined.
    Local Notation dev:=(Protection.limited false io).
    Theorem identical m l w:P m -> HeadShape.cleared l -> respond dev m l w=respond io m l w.
    Proof.
      intros K H. destruct w as [[b f] oe]. unfold respond.
      destruct ((oe=?252) && (b<?256));[|reflexivity].
      destruct l as [|h k bs|q|xs|q bs];try reflexivity.
      - unfold begin_read. cbn [read Protection.limited]. destruct (read io m q) as [[u v]|] eqn:T.
        + now rewrite (readable D _ _ _ _ K H T).
        + now destruct (Protection.allowed _ _ _).
      - unfold put_byte. cbv zeta. cbn [write Protection.limited].
        match goal with |- context [write io m q ?x]=>destruct (write io m q x) eqn:T end.
        + now rewrite (writable D _ _ _ _ K H T).
        + now destruct (Protection.allowed _ _ _).
    Qed.
    Local Opaque respond PhysicalState.observe PhysicalState.tick Processor.rule_step.
    Theorem runs fuel m l s:P m -> HeadShape.cleared l -> HeadShape.safe s ->
      Closed.run dev fuel m l s=Closed.run io fuel m l s.
    Proof.
      revert m l s. induction fuel as [|n IH];intros m l s K H S0;[reflexivity|].
      cbn [Closed.run]. rewrite (identical _ _ _ K H).
      destruct (respond io m l _) as [[c|a c r u es]|] eqn:E;try reflexivity.
      rewrite IH;[reflexivity|exact (BoundedPort.preserves _ _ _ _ _ _ _ _ _ _ (stable D) K E)|
        exact (HeadShape.step _ _ _ _ _ _ _ _ _ S0 H E)|exact (HeadShape.cycle _ _ S0)].
    Qed.
    Theorem trace ps b m l z:P m -> HeadShape.cleared l -> HeadShape.safe (PhysicalState.project b) ->
      Closed.conversation dev m l (Closed.history b ps) z ->
      Closed.conversation io m l (Closed.history b ps) z.
    Proof.
      revert b m l z. induction ps as [|p ps IH];intros b m l z K H S0 C.
      { change (Closed.conversation dev m l [] z) in C. inversion C. }
      rewrite Closed.head in C |- *.
      inversion C as [m0 l0 w0 code R|m0 l0 w0 a c r u es hs y R T|
        m0 l0 w0 p0 hs z0 V A F T];subst.
      - rewrite (identical _ _ _ K H) in R. constructor. exact R.
      - rewrite (identical _ _ _ K H) in R. eapply Closed.Accepted;[exact R|]. apply IH.
        + exact (BoundedPort.preserves _ _ _ _ _ _ _ _ _ _ (stable D) K R).
        + exact (HeadShape.step _ _ _ _ _ _ _ _ _ S0 H R).
        + rewrite <-PhysicalState.next. apply HeadShape.cycle,S0.
        + exact T.
      - eapply Closed.Held;[exact V|exact A|exact F|]. apply IH;try assumption.
        rewrite <-PhysicalState.next. apply HeadShape.cycle,S0.
    Qed.
  End Port.
End GuestAccess.
