(* SPDX-License-Identifier: Apache-2.0 *)
(* Transport a store implementation across the complete AIGER / core
   feedback loop, without requiring it to keep an unbounded write log. *)
From Sable Require Export GuardLink RamPort.
From Coq Require Import NArith Bool List.
Import ListNotations Peripheral GuardStore RamPort.
Module RamLink.
  Local Open Scope N_scope.
  Local Opaque probe send GuardRun.latch GuardRun.output.
  Section Pair.
    Context {A B:Type} (P:A->B->Prop) (fast:Peripheral.port A) (model:Peripheral.port B).
    Hypothesis H:refines P fast model.
    Lemma symmetric:refines (fun y x=>P x y) model fast.
    Proof.
      constructor.
      - intros s m q K. pose proof (reads _ _ _ H _ _ q K) as V.
        destruct (read fast m q) as [[t x]|],(read model s q) as [[u y]|];try exact V.
        exact (conj (proj1 V) (eq_sym (proj2 V))).
      - intros s m q v K. pose proof (writes _ _ _ H _ _ q v K) as V.
        destruct (write fast m q v),(write model s q v);exact V.
    Qed.
    Definition effect (a:GuardPort.effect A) (b:GuardPort.effect B):=
      GuardPort.pins a=GuardPort.pins b /\ GuardPort.log a=GuardPort.log b /\
        P (GuardPort.state a) (GuardPort.state b).
    Theorem commit m s wr q v n:P m s ->
      effect (GuardPort.commit fast m wr q v n) (GuardPort.commit model s wr q v n).
    Proof.
      intro K. unfold GuardPort.commit. destruct wr.
      - pose proof (writes _ _ _ H _ _ q v K) as V.
        destruct (write fast m q v),(write model s q v);cbn [both] in V;try contradiction.
        + exact (conj eq_refl (conj eq_refl V)).
        + exact (conj eq_refl (conj eq_refl K)).
      - pose proof (reads _ _ _ H _ _ q K) as V.
        destruct (read fast m q) as [[t x]|],(read model s q) as [[u y]|];cbn [both] in V;try contradiction.
        + cbn [both fst snd] in V. destruct V as [G ->]. exact (conj eq_refl (conj eq_refl G)).
        + exact (conj eq_refl (conj eq_refl K)).
    Qed.
    Theorem access a m s n:P m s ->
      effect (GuardStore.access fast a m n) (GuardStore.access model a s n).
    Proof.
      intro K. unfold GuardStore.access. destruct (_ && _);[apply commit;exact K|].
      exact (conj eq_refl (conj eq_refl K)).
    Qed.
    Lemma edge q m s e w:P m s ->
      back fast q m e w=back model q s e w /\
      update fast q m e w=update model q s e w /\
      P (GuardStore.store fast q m e w) (GuardStore.store model q s e w).
    Proof.
      intro K. destruct (access (probe q e w) _ _ (noise e) K) as [R [_ D]].
      unfold back,GuardStore.output,update,stimulus,serve. rewrite R. exact (conj eq_refl (conj eq_refl D)).
    Qed.
    Theorem forward q m es hs u t c:GuardLink.connected fast q m es hs u t c ->
      forall s,P m s -> exists v,GuardLink.connected model q s es hs u v c /\ P t v.
    Proof.
      revert q m hs. induction es as [|e es IH];intros q m [|[p w] hs] C s K;
        cbn [GuardLink.connected] in C;try contradiction.
      - destruct C as [-> [-> ->]]. exists s. exact (conj (conj eq_refl (conj eq_refl eq_refl)) K).
      - destruct (edge q m s e w K) as [R [D V]]. destruct C as [-> G].
        rewrite D in G. destruct (GuardPort.halted (snd (fst w))) eqn:F.
        + destruct G as [-> [<- [<- ->]]].
          exists (GuardStore.store model q s e w). split;[|exact V].
          cbn [GuardLink.connected]. rewrite F. exact (conj R (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
        + destruct (IH _ _ _ G _ V) as [v [U T]]. exists v. split;[|exact T].
          cbn [GuardLink.connected]. rewrite F. exact (conj R U).
    Qed.
  End Pair.
  Theorem reverse {A B:Type} (P:A->B->Prop) (fast:Peripheral.port A) (model:Peripheral.port B)
    (H:refines P fast model) q s es hs u v c:
    GuardLink.connected model q s es hs u v c ->
    forall m,P m s -> exists t,GuardLink.connected fast q m es hs u t c /\ P t v.
  Proof. exact (forward _ _ _ (symmetric _ _ _ H) _ _ _ _ _ _ _). Qed.
End RamLink.
