(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Bool NArith Lia.
Import ListNotations.

Module Wire.
  (* The no-reset, no-fault write channel. The head is the currently
     presented byte. A low READY repeats it with no transfer. *)
  Definition byte := N.
  Definition packet := list byte.
  Fixpoint le (width : nat) (v : N) : packet :=
    match width with
    | 0 => []
    | S n => N.land v 255 :: le n (N.shiftr v 8)
    end.
  Definition value_write (slot v : N) := 242%N :: le 4 slot ++ le 8 v.

  Fixpoint run (ready : list bool) (pending : packet) : packet * packet :=
    match ready, pending with
    | [], _ => ([], pending)
    | _, [] => ([], [])
    | true :: rs, x :: xs =>
         let '(sent, todo) := run rs xs in (x :: sent, todo)
    | false :: rs, _ => run rs pending
    end.

  Lemma hold rs p : run (false :: rs) p = run rs p.
  Proof. destruct p as [|x p]; [destruct rs as [|[] rs] |]; reflexivity. Qed.

  Definition capacity (rs : list bool) := count_occ Bool.bool_dec rs true.
  Lemma progress rs p :
    run rs p = (firstn (capacity rs) p, skipn (capacity rs) p).
  Proof.
    unfold capacity. revert p. induction rs as [|b rs IH]; intro p.
    - reflexivity.
    - destruct b; destruct p; simpl; try rewrite IH;
        rewrite ?firstn_nil, ?skipn_nil; reflexivity.
  Qed.

  Theorem no_loss_or_duplication rs p :
    fst (run rs p) ++ snd (run rs p) = p.
  Proof. rewrite progress. apply firstn_skipn. Qed.

  Theorem complete rs p : length p <= capacity rs -> run rs p = (p, []).
  Proof.
    intros H. rewrite progress, firstn_all2, skipn_all2; auto.
  Qed.

  Theorem write_complete rs slot v :
    13 <= capacity rs -> run rs (value_write slot v) = (value_write slot v, []).
  Proof. intro H. apply complete. exact H. Qed.
End Wire.
