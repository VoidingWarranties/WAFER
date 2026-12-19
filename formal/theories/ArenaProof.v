(* SPDX-License-Identifier: Apache-2.0 *)
(* A successful measurement certifies the exact first halt at the
   requested memory quota, starting with the original image. *)
From Sable Require Export ArenaReturn ArenaSeed.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaProof.
  Import ArenaWord ArenaHeap ArenaCode ArenaLink.
  Local Open Scope nat_scope.
  Local Opaque num high TreeImage.firmware ArenaCode.enter ArenaCode.leave.
  Local Notation cap:=TreeProfile.cap.
  Local Notation gc:=TreeProfile.collect.
  Local Notation walk:=(TreeBudget.walk gc cap).
  Definition sound f:=forall q v,f q=Some v -> forall h,valid h q -> follows h q v.
  Lemma once:sound step.
  Proof.
    intros [p b ds rs a n] v X h V. unfold step in X.
    destruct (safe _) eqn:G;[|discriminate]. pose proof (enough _ _ V G) as D.
    destruct p;[apply (ArenaFetch.issued _ _ _ _ _ _ _ D)|
      apply (ArenaReturn.issued _ _ _ _ _ _ _ D)|discriminate];exact X.
  Qed.
  Lemma combine h q t v:follows h q t -> pc t<>Finish ->
    (forall g,valid g t -> follows g t v) -> follows h q v.
  Proof.
    intros [u [i [U [E [P K]]]]] D G.
    destruct (G u U) as [w [j [V [W [L T]]]]].
    exists w,(i+j). split;[exact V|]. split;[lia|]. split;[lia|].
    assert (H:location (pc t)<>0%N) by (destruct (pc t);cbn [location];congruence).
    now rewrite (TreeBudget.append _ _ _ _ _ _ _ K H).
  Qed.
  Lemma chain f g:sound f -> sound g -> sound (compose f g).
  Proof.
    intros X Y q v. unfold compose. destruct (f q) as [t|] eqn:K;[|discriminate].
    intros F h V. pose proof (X _ _ K h V) as P. destruct (pc t) eqn:E.
    - exact (combine _ _ _ _ P ltac:(congruence) (Y _ _ F)).
    - exact (combine _ _ _ _ P ltac:(congruence) (Y _ _ F)).
    - now injection F as <-.
  Qed.
  Lemma many p:sound (times p).
  Proof.
    induction p as [p IH|p IH|];cbn [times].
    - exact (chain _ _ (chain _ _ IH IH) once).
    - exact (chain _ _ IH IH).
    - exact once.
  Qed.
  Definition starts h ds:=TreeArena.Arena h (map num ds) [].
  Lemma ready h ds b:allowed (room b)=true -> represents h b -> length ds=2 ->
    valid h (initial b ds) /\ (TreeArena.usage (starts h ds)+1<=cap)%N.
  Proof.
    intros V M E. split.
    - split;[exact M|]. split;[exact V|].
      change (num 3=length ds+1). now rewrite E,(proj1 (proj2 ArenaLink.small)).
    - unfold TreeArena.usage,TreeArena.size,TreeArena.depth,starts.
      cbn [TreeArena.data TreeArena.words TreeArena.ram length]. rewrite map_length,E.
      pose proof (limit _ V) as Y. rewrite <-same_nat in Y.
      pose proof (proj1 M). pose proof (proj1 (proj2 M)).
      change (N.max (N.of_nat (TreeHeap.top h)) 2+1<=cap)%N.
      unfold cap in *. change (N.of_nat (num (room b))+8<=8388608)%N in Y.
      change (N.max (N.of_nat (TreeHeap.top h)) 2+1<=8388608)%N. lia.
  Qed.
  Lemma execute h ds b k:allowed (room b)=true -> represents h b -> length ds=2 ->
    check b ds k=true -> exists v,TreeBudget.accepted gc cap k (starts h ds) v.
  Proof.
    intros C M L. destruct (ready _ _ _ C M L) as [V X].
    assert (Y:walk 1 0 (starts h ds)=Some (2%N,at_state h (initial b ds))).
    { rewrite ArenaFlow.bounded;[reflexivity|exact X]. }
    unfold check. destruct k as [|p];[discriminate|].
    destruct (times _ _) as [q|] eqn:D;[|discriminate].
    destruct (pc q) eqn:T;try discriminate. rewrite N.eqb_eq. intro N0.
    destruct (many _ _ _ D _ V) as [u [j [_ [S0 [_ P]]]]].
    cbn [initial elapsed pc location] in S0,P. rewrite one in S0.
    exists (at_state u q). split;[lia|]. split;[lia|].
    rewrite <-N0,via,S0,(TreeBudget.append _ _ _ _ _ _ _ Y ltac:(discriminate)).
    now rewrite T in P.
  Qed.
  Theorem bounded width xs n ys k:
    ArenaInput.measure width TreeImage.firmware xs n ys k=true ->
    exists v,TreeBudget.accepted gc cap k (TreeInit.start xs n ys) v.
  Proof.
    unfold ArenaInput.measure. destruct (ArenaInput.image _ _) as [a|] eqn:I;[|discriminate].
    destruct (ArenaInput.input _ _ _ _) as [[b ds]|] eqn:X;[|discriminate].
    destruct (ArenaSeed.rom _ _ I) as [C R].
    destruct (ArenaSeed.assembled _ _ _ _ _ _ _ R X) as [[P W] [E [L A0]]].
    intro V. destruct (execute _ _ _ _ ltac:(now rewrite W) P L V) as [q Q].
    exists q. unfold starts in Q. rewrite E,<-A0 in Q.
    destruct (TreeInit.start xs n ys). exact Q.
  Qed.
End ArenaProof.
