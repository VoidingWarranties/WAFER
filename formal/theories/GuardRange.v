(* SPDX-License-Identifier: Apache-2.0 *)
(* No counter overflow can corrupt packet reconstruction at a clock edge.
   This proof does not assume a cooperative core or a truthful RAM. *)
From Sable Require Export GuardCheck.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardRange.
  Local Open Scope N_scope.
  Definition counters s := (GuardPort.beat s<=5)%nat /\ (GuardPort.idx s<=GuardPort.last s)%nat /\
    (GuardPort.beat s<>5%nat -> GuardPort.idx s=O).
  Lemma accept s x f p : counters s -> counters (GuardPort.accept s x f p).
  Proof.
    unfold counters,GuardPort.accept,GuardPort.head,GuardPort.payload,GuardPort.final.
    intros [B [I C]].
    destruct (Nat.eqb_spec (GuardPort.beat s) 0).
    - cbn [GuardPort.beat GuardPort.idx]. lia.
    - destruct (Nat.eqb_spec (GuardPort.beat s) 5).
      + destruct (Nat.eqb_spec (GuardPort.idx s) (GuardPort.last s));
        unfold GuardPort.last in *;cbn [negb GuardPort.beat GuardPort.idx GuardPort.header];lia.
      + unfold GuardPort.last in *. cbn [negb GuardPort.beat GuardPort.idx GuardPort.header]. lia.
  Qed.
  Lemma empty:counters GuardPort.zero.
  Proof. unfold counters. cbn [GuardPort.zero GuardPort.beat GuardPort.idx]. lia. Qed.
  Lemma packet b p: counters (GuardMode.packet b) -> counters (GuardMode.packet (GuardMode.tick b p)).
  Proof.
    cbn [GuardMode.tick GuardMode.packet]. unfold GuardMode.advance,GuardPort.next. intro R.
    destruct (_ || _);[apply empty|]. destruct (GuardPort.ack _ _ _ _ _ _);auto using accept.
  Qed.
  Lemma num_bound n (x:wire n) f: num x f<modulus n.
  Proof.
    assert (A:Blast.Sound Aiger.digital eq) by
      (constructor;cbn;intros;subst;reflexivity).
    destruct (BitNet.sound x (v:=f)(f:=f) A (fun i=>eq_refl)) as [u [_ <-]].
    apply Bits.to_N_bounded.
  Qed.
  Definition fits b:=Forall (fun '(n,x)=>x<modulus n) (GuardMode.registers b).
  Lemma scalar b:flag b<modulus 1.
  Proof. destruct b;reflexivity. Qed.
  Lemma current f: fits (GuardWords.state f).
  Proof.
    unfold fits,GuardMode.registers,GuardWords.state,GuardWords.serializer.
    cbn [GuardMode.packet GuardMode.completed GuardMode.status GuardMode.mode GuardPort.header GuardPort.addr GuardPort.fetching
      GuardPort.beat GuardPort.idx GuardPort.partial GuardPort.response].
    rewrite !N2Nat.id. repeat (apply Forall_cons;[first [apply num_bound|apply scalar]|]).
    apply Forall_nil.
  Qed.
  Lemma clock f : counters (GuardMode.packet (GuardWords.state f)) ->
    fits (GuardMode.tick (GuardWords.state f) (GuardWords.input f)).
  Proof.
    intro C. pose proof (packet _ (GuardWords.input f) C) as H.
    change (counters (GuardMode.advance (GuardWords.state f) (GuardWords.input f))) in H.
    pose proof (proj1 (GuardShift.length_ok
      (GuardPort.header (GuardMode.advance (GuardWords.state f) (GuardWords.input f))))) as T.
    unfold counters,GuardPort.last in H. unfold Peripheral.bytes in T.
    unfold fits,GuardMode.registers. cbn [GuardMode.tick GuardMode.packet GuardMode.completed GuardMode.status GuardMode.mode].
    repeat (apply Forall_cons;[|]);try apply Forall_nil;try apply scalar.
    - rewrite <-GuardNext.report. apply num_bound.
    - rewrite <-GuardNext.d_header. apply num_bound.
    - rewrite <-GuardNext.d_address. apply num_bound.
    - rewrite <-GuardNext.mode. apply num_bound.
    - change (modulus 3) with 8. lia.
    - change (modulus 3) with 8. lia.
    - rewrite <-GuardNext.d_partial. apply num_bound.
    - rewrite <-GuardNext.d_response. apply num_bound.
  Qed.
  Lemma initial : fits GuardMode.reset.
  Proof. repeat (apply Forall_cons;[reflexivity|]). apply Forall_nil. Qed.
  Lemma initial_bits n x tail :
    firstn n (encode (n,x)++tail)=encode (n,x).
  Proof.
    assert (H:length (encode (n,x))=n) by apply vect_to_list_length.
    rewrite firstn_app,H,Nat.sub_diag,app_nil_r.
    now rewrite <-H at 1;apply firstn_all.
  Qed.
  Definition within (z:nat*N):=let '(n,x):=z in x<modulus n.
  Lemma injective xs ys :
    Forall within xs -> Forall within ys -> map fst xs=map fst ys ->
    flat_map encode xs=flat_map encode ys -> xs=ys.
  Proof.
    revert ys. induction xs as [|[n x] xs IH];intros [|[m y] ys] A B U V;
      try reflexivity;try discriminate.
    inversion A as [|? ? X L];subst. inversion B as [|? ? Y R];subst.
    cbn [map fst] in U. injection U as E U. subst m.
    cbn [flat_map] in V.
    pose proof (f_equal (firstn n) V) as F. rewrite !initial_bits in F.
    assert (Q:x=y).
    { unfold encode in F. apply vect_to_list_inj in F. cbn [fst snd] in F.
      rewrite <-(Bits.to_N_of_N_lt x n X),<-(Bits.to_N_of_N_lt y n Y).
      now rewrite F. }
    subst y. apply app_inv_head in V. f_equal. eauto.
  Qed.
  Definition encoded b:=flat_map encode (GuardMode.registers b).
  Lemma size b : length (encoded b)=180%nat.
  Proof. unfold encoded,GuardMode.registers. cbn [flat_map]. rewrite !app_length.
    unfold encode. rewrite !vect_to_list_length. reflexivity. Qed.
  Lemma flag_inj x y : flag x=flag y -> x=y.
  Proof. destruct x,y;congruence || (unfold flag;discriminate). Qed.
  Lemma banks b c:fits b -> fits c -> encoded b=encoded c -> b=c.
  Proof.
    assert (L:map fst (GuardMode.registers b)=map fst (GuardMode.registers c)) by reflexivity.
    intros A B C.
    assert (H:GuardMode.registers b=GuardMode.registers c).
    { eapply injective;[| |exact L|exact C];
        [exact A|exact B]. }
    clear A B C L.
    destruct b as [m d t [i j h w a x r]],c as [m' d' t' [i' j' h' w' a' x' r']].
    cbn [GuardMode.registers GuardMode.packet GuardMode.completed GuardMode.status GuardMode.mode GuardPort.header GuardPort.addr GuardPort.fetching
      GuardPort.beat GuardPort.idx GuardPort.partial GuardPort.response] in H.
    injection H. intros. repeat match goal with
      | E:flag _=flag _ |- _ => apply flag_inj in E
      | E:N.of_nat _=N.of_nat _ |- _ => apply Nat2N.inj in E
      end. now subst.
  Qed.
End GuardRange.
