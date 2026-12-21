(* SPDX-License-Identifier: Apache-2.0 *)
(* Cancellation of an acknowledged path from any completed conversation,
   including arbitrary ready-low cycles. No fuel bound on either run. *)
From WAFER Require Export Path.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module Frontier.
  Local Opaque tick observe respond rule_step.
  Section Dialogue.
    Context {M:Type} (io:port M).
    Definition observed m l s z :=
      exists b ps,project b=s /\ Closed.conversation io m l (Closed.history b ps) z.
    Lemma nonzero m l s z : observed m l s z -> (0<Closed.clocks z)%nat.
    Proof.
      intros [b [ps [_ C]]]. induction C;cbn [Closed.clocks Closed.finish Closed.prefix];lia.
    Qed.
    Lemma decided m l s z :
      observed m l s z -> forall fuel w,Closed.run io fuel m l s=Some w -> z=w.
    Proof. intros [b [ps [<- C]]]. exact (Closed.unique _ _ _ _ _ _ C). Qed.
    Lemma edge m l s b c m' l' t es z :
      enabled (observe s) && negb (Closed.valid s)=false ->
      respond io m l (observe s)=Some (Drive b c l' m' es) ->
      tick s (Cycle.pads b c)=t -> observed m l s z ->
      exists w,observed m' l' t w /\ z=Closed.prefix es w.
    Proof.
      intros V A <- [a [ps [B C]]]. revert a B C.
      induction ps as [|p ps IH];intros a B C.
      { change (Closed.conversation io m l [] z) in C. inversion C. }
      rewrite Closed.head,B in C.
      inversion C as [m0 l0 w0 code R|m0 l0 w0 x y t u fs hs w R D|
                      m0 l0 w0 p0 hs z0 E F G D]; subst.
      - congruence.
      - rewrite A in R. inversion R;subst.
        exists w. split;[|reflexivity]. eexists. exists ps.
        split;[rewrite next;reflexivity|exact D].
      - rewrite E in V. cbn [andb] in V. apply negb_false_iff,Closed.active_ok in V.
        exact (IH _ (proj1 (wait_hardware _ _ V F G)) D).
    Qed.
    Theorem strip m l s n es m' l' t :
      Path.moves io m l s n es m' l' t ->
      forall z,observed m l s z ->
      exists w,observed m' l' t w /\ z=Path.add n es w.
    Proof.
      intro P. induction P;intros z E.
      - exists z. split;[exact E|destruct z;reflexivity].
      - exact (edge _ _ _ _ _ _ _ _ _ _ H H0 H1 E).
      - destruct (IHP1 _ E) as [w [O ->]]. destruct (IHP2 _ O) as [u [Q ->]].
        exists u. split;[exact Q|]. unfold Path.add.
        cbn [Closed.log Closed.state Closed.status Closed.clocks]. now rewrite app_assoc,Nat.add_assoc.
    Qed.
    Corollary cost m l s n es m' l' t z :
      Path.moves io m l s n es m' l' t -> observed m l s z -> (n<Closed.clocks z)%nat.
    Proof.
      intros P E. destruct (strip _ _ _ _ _ _ _ _ P _ E) as [w [O ->]].
      cbn [Path.add Closed.clocks]. pose proof (nonzero _ _ _ _ O). lia.
    Qed.
  End Dialogue.
End Frontier.
