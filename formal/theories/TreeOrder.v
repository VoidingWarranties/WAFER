(* SPDX-License-Identifier: Apache-2.0 *)
(* Preserve the exact stable tie-breaking order of the journal. *)
From WAFER Require Export TreeCombine Request.
From Coq Require Import List Lia.
Module TreeOrder.
  Lemma sufficient n xs ys:
    (List.length xs+List.length ys<=n)%nat ->
    TreeCombine.steps n xs ys=Journal.Events.merge xs ys.
  Proof.
    revert xs ys. induction n as [|n IH];intros [|x l] [|y r] H;
      cbn [List.length] in H;try lia;try reflexivity.
    change ((if TreeCombine.before x y
      then x::TreeCombine.steps n l (y::r) else y::TreeCombine.steps n (x::l) r)
      =(if TreeCombine.before x y
        then x::Journal.Events.merge l (y::r) else y::Journal.Events.merge (x::l) r)).
    destruct (TreeCombine.before x y);f_equal;apply IH;cbn [List.length];lia.
  Qed.
  Lemma merge xs ys:TreeCombine.merge xs ys=Journal.Events.merge xs ys.
  Proof. apply sufficient. reflexivity. Qed.
End TreeOrder.
