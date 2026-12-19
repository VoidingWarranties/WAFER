(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Module Handoff.
  (* Cold reset starts a new generation. Within one generation the
     environment may wait indefinitely, revoke a seal or report a fault. *)
  Inductive phase :=
    | Idle | Boot1 | Boot2 | Boot | Prepare | Start1 | Start2 | Start
    | Ready | Call1 | Call2 | Call | Aborted.
  Inductive event :=
    | Quiet | Seal | Success | Trap | Commit | WithStart | Launch | Fault.
  Definition next p e :=
    match e with
    | Fault => Aborted
    | _ =>
      match p with
      | Idle => match e with Seal => Boot1 | _ => Idle end
      | Boot1 => Boot2 | Boot2 => Boot
      | Boot => match e with Success => Prepare | Trap => Aborted | _ => Boot end
      | Prepare => match e with Commit => Ready | WithStart => Start1 | _ => Prepare end
      | Start1 => Start2 | Start2 => Start
      | Start => match e with Success => Ready | Trap => Aborted | _ => Start end
      | Ready => match e with Launch => Call1 | _ => Ready end
      | Call1 => Call2 | Call2 => Call
      | Call => match e with Success | Trap => Ready | _ => Call end
      | Aborted => Aborted
      end
    end.
  Definition key p :=
    match p with
    | Idle => 0 | Boot1 => 1 | Boot2 => 2 | Boot => 3 | Prepare => 4
    | Start1 => 5 | Start2 => 6 | Start => 7 | Ready => 8
    | Call1 => 9 | Call2 => 10 | Call => 11 | Aborted => 12
    end.
  Definition arg e :=
    match e with
    | Quiet => 0 | Seal => 1 | Success => 2 | Trap => 3
    | Commit => 4 | WithStart => 5 | Launch => 6 | Fault => 7
    end.
  Definition decode n :=
    match n with
    | 0 => Idle | 1 => Boot1 | 2 => Boot2 | 3 => Boot | 4 => Prepare
    | 5 => Start1 | 6 => Start2 | 7 => Start | 8 => Ready
    | 9 => Call1 | 10 => Call2 | 11 => Call | _ => Aborted
    end.
  Definition input n :=
    match n with
    | 0 => Quiet | 1 => Seal | 2 => Success | 3 => Trap
    | 4 => Commit | 5 => WithStart | 6 => Launch | _ => Fault
    end.
  Definition table := map (fun x => key (next (decode (x/8)) (input (x mod 8)))) (seq 0 128).
  Theorem lookup p e :
    nth_error table (8 * key p + arg e) = Some (key (next p e)).
  Proof. destruct p,e; vm_compute; reflexivity. Qed.

  Definition published p :=
    match p with Ready | Call1 | Call2 | Call => true | _ => false end.
  Definition private p :=
    match p with Boot1 | Boot2 | Boot => true | _ => false end.
  Definition rank p := if published p then 8 else key p.
  Definition starts p e :=
    match p,e with Prepare,WithStart => 1 | _,_ => 0 end.
  Definition commits p e :=
    match p,e with Prepare,WithStart | Prepare,Commit => 1 | _,_ => 0 end.
  Definition finishes p e :=
    match p,e with Start,Success | Prepare,Commit => 1 | _,_ => 0 end.
  Definition sealed p e := match p,e with Idle,Seal => 1 | _,_ => 0 end.
  Definition loaded p e := match p,e with Boot,Success => 1 | _,_ => 0 end.

  Fixpoint run p es :=
    match es with [] => p | e::tl => run (next p e) tl end.
  Fixpoint count (what:phase -> event -> nat) p es :=
    match es with [] => 0 | e::tl => what p e + count what (next p e) tl end.

  Lemma monotone p e : rank p <= rank (next p e).
  Proof. destruct p,e; cbn; lia. Qed.
  Theorem rank_trace p es : rank p <= rank (run p es).
  Proof.
    revert p. induction es as [|e es IH]; intro p; [apply le_n|].
    exact (Nat.le_trans _ _ _ (monotone p e) (IH (next p e))).
  Qed.
  Theorem revoked p es : 4 <= rank p -> private (run p es) = false.
  Proof.
    intro H. pose proof (rank_trace p es) as M.
    destruct (run p es); try reflexivity; cbn in M; lia.
  Qed.
  Theorem fail_closed es : run Aborted es = Aborted.
  Proof. induction es as [|e es IH]; [reflexivity|destruct e; exact IH]. Qed.
  Theorem start_trap es : run Start (Trap::es) = Aborted.
  Proof. apply fail_closed. Qed.
  Theorem lose_seal p es : run p (Fault::es) = Aborted.
  Proof. apply fail_closed. Qed.
  Theorem reset_gap p e :
    next p e = Boot2 -> p = Boot1.
  Proof. destruct p,e; simpl; congruence. Qed.
  Theorem commit_once p es :
    count commits p es <= (if rank p <=? 4 then 1 else 0).
  Proof.
    revert p. induction es as [|e es IH]; intro p; [apply Nat.le_0_l|].
    specialize (IH (next p e)). cbn [count].
    destruct p,e; cbn in *; lia.
  Qed.
  Theorem start_once p es : count starts p es <= 1.
  Proof.
    assert (L: count starts p es <= count commits p es).
    { clear -p es. revert p. induction es as [|e es IH]; intro p; [apply le_n|].
      cbn [count]. apply Nat.add_le_mono; [destruct p,e; cbn; lia|apply IH]. }
    pose proof (commit_once p es). destruct (rank p <=? 4); lia.
  Qed.

  (* Equalities at every published prefix. The two permitted publication
     routes are commit without start, or success after a unique start. *)
  Definition history p seal load commit start finish :=
    match p with
    | Idle => seal = 0 /\ load = 0 /\ commit = 0 /\ start = 0 /\ finish = 0
    | Boot1 | Boot2 | Boot => seal = 1 /\ load = 0 /\ commit = 0 /\ start = 0 /\ finish = 0
    | Prepare => seal = 1 /\ load = 1 /\ commit = 0 /\ start = 0 /\ finish = 0
    | Start1 | Start2 | Start => seal = 1 /\ load = 1 /\ commit = 1 /\ start = 1 /\ finish = 0
    | Aborted => True
    | _ => seal = 1 /\ load = 1 /\ commit = 1 /\ start <= 1 /\ finish = 1
    end.
  Lemma advance p e a b c d f :
    history p a b c d f ->
    history (next p e) (a+sealed p e) (b+loaded p e) (c+commits p e)
            (d+starts p e) (f+finishes p e).
  Proof. destruct p,e; cbn; intuition lia. Qed.
  Lemma prefix p es a b c d f :
    history p a b c d f ->
    history (run p es) (a+count sealed p es) (b+count loaded p es)
            (c+count commits p es) (d+count starts p es) (f+count finishes p es).
  Proof.
    revert p a b c d f. induction es as [|e es IH]; intros p a b c d f H.
    - cbn. now rewrite !Nat.add_0_r.
    - cbn [count run]. rewrite !Nat.add_assoc. apply IH. now apply advance.
  Qed.
  Theorem publication es : published (run Idle es) = true ->
    count sealed Idle es = 1 /\ count loaded Idle es = 1 /\
    count commits Idle es = 1 /\ count starts Idle es <= 1 /\ count finishes Idle es = 1.
  Proof.
    pose proof (prefix Idle es 0 0 0 0 0 (conj eq_refl (conj eq_refl
      (conj eq_refl (conj eq_refl eq_refl))))) as H.
    destruct (run Idle es); cbn; try discriminate; intros; exact H.
  Qed.
End Handoff.
