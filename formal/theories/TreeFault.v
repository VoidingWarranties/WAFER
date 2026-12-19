(* SPDX-License-Identifier: Apache-2.0 *)
(* A finite store may turn a successful write into an allocation
   fault. There is no change to completed reads or earlier writes.
   A fault terminates the core on the very next sampled status. *)
From Sable Require Export Protection.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module TreeFault.
  Local Open Scope N_scope.
  Local Opaque observe tick.
  Section Device.
    Context {M:Type} (io dev:port M) (denied:M->command->Prop).
    Record partial:Prop:=Partial {
      reads:forall m q,read dev m q=read io m q;
      writes:forall m q v,write dev m q v=write io m q v \/
        (write dev m q v=None /\ denied m q /\ exists u,write io m q v=Some u)
    }.
    Hypothesis P:partial.
    Lemma effect m l w r:respond io m l w=Some r ->
      respond dev m l w=Some r \/ exists q,denied m q /\ enabled w=true /\
        respond dev m l w=Some (Drive 0 3 Idle m [Failed q]).
    Proof.
      destruct w as [[b f] oe]. unfold respond.
      destruct ((oe=?252) && (b<?256));[|discriminate].
      destruct l as [|h k bs|q|xs|q bs];cbv zeta;intros E;try (left;exact E).
      - unfold begin_read in *. rewrite (reads P). now left.
      - destruct (N.eqb_spec f 4) as [->|F];[|discriminate].
        unfold put_byte in *. cbv zeta in *.
        match type of E with (if ?t then _ else _)=_=>destruct t end;[|now left].
        match type of E with context [write io m q ?x]=>destruct (writes P m q x)
          as [W|[W [H _]]] end.
        + rewrite W. now left.
        + rewrite W. right. exists q. now repeat split.
    Qed.
    Local Opaque respond.
    Lemma fault m l s q:enabled (observe s) && negb (Closed.valid s)=false ->
      enabled (observe s)=true -> respond dev m l (observe s)=Some (Drive 0 3 Idle m [Failed q]) ->
      Closed.run dev 2 m l s=Some (Closed.prefix [Failed q] (Closed.finish m 10)).
    Proof.
      intros V B E. cbn [Closed.run]. rewrite V,E,B in *.
      apply negb_false_iff,Closed.active_ok in V.
      destruct (PhysicalState.fault s (Cycle.pads 0 3) V eq_refl eq_refl eq_refl) as [H K].
      rewrite (BusStep.status _ H),K. reflexivity.
    Qed.
    Definition refused z:=Closed.status z=10 /\
      exists q,denied (Closed.state z) q /\ In (Failed q) (Closed.log z).
    Theorem execute k m l s z:Closed.run io k m l s=Some z ->
      Closed.run dev k m l s=Some z \/ exists j u,(j<=S k)%nat /\
        Closed.run dev j m l s=Some u /\ refused u.
    Proof.
      revert m l s z. induction k as [|k IH];intros m l s z;[discriminate|].
      intro J. cbn [Closed.run] in J. destruct (_ && _) eqn:V;[discriminate|].
      destruct (respond io _ _ _) as [r|] eqn:R;[|discriminate].
      destruct (effect _ _ _ _ R) as [F|[q [D [B U]]]].
      2:{ right. exists 2%nat, (Closed.prefix [Failed q] (Closed.finish m 10)).
          split;[lia|]. split;[now apply fault|]. split;[reflexivity|].
          exists q. split;[exact D|now left]. }
      destruct r as [c|a c t u es];[left;cbn [Closed.run];now rewrite V,F|].
      destruct (Closed.run io k _ _ _) as [w|] eqn:E;[|discriminate].
      injection J as <-. destruct (IH _ _ _ _ E) as [G|[j [v [H [K [Z [q [L A]]]]]]]].
      - left. cbn [Closed.run]. now rewrite V,F,G.
      - right. exists (S j),(Closed.prefix es v). split;[lia|].
        split;[cbn [Closed.run];now rewrite V,F,K|]. split;[exact Z|].
        exists q. split;[exact L|]. apply in_or_app. now right.
    Qed.
  End Device.
End TreeFault.
