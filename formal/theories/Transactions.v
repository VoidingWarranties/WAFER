(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List Arith NArith Bool Lia.
From Sable Require Import Wire.
Import ListNotations Wire.

Module Transactions.
  Open Scope N_scope.
  Fixpoint unpack (bs:packet) : N :=
    match bs with [] => 0 | b::tl => b + 256 * unpack tl end.
  Theorem unpack_le width v :
    v < 256 ^ N.of_nat width -> unpack (le width v) = v.
  Proof.
    revert v. induction width as [|w IH]; intros v H.
    - cbn in *. lia.
    - cbn [le unpack]. rewrite Nat2N.inj_succ, N.pow_succ_r in H by lia.
      rewrite N.shiftr_div_pow2.
      change (N.land v (N.ones 8) + 256 * unpack (le w (v / 256)) = v).
      rewrite N.land_ones, IH.
      + change (v mod 256 + 256 * (v/256) = v).
        rewrite N.add_comm. symmetry. apply N.div_mod. discriminate.
      + apply N.Div0.div_lt_upper_bound; exact H.
  Qed.
  Lemma le_length n v : length (le n v) = n.
  Proof. revert v; induction n; intros; cbn; auto. Qed.
  Theorem value_abi slot v : slot < 2^32 -> v < 2^64 ->
    let frame := value_write slot v in
    length frame = 13%nat /\ hd 0 frame = 242 /\
    unpack (firstn 4 (tl frame)) = slot /\ unpack (skipn 5 frame) = v.
  Proof.
    intros A B. cbv zeta. split; [reflexivity|]. split; [reflexivity|].
    change (unpack (le 4 slot) = slot /\ unpack (le 8 v) = v).
    split; apply unpack_le; assumption.
  Qed.
  Close Scope N_scope.

  Inductive beat := Hold | Ack | Stop | Reset.
  Inductive outcome :=
    | Pending (prefix remaining:packet)
    | Commit (all:packet)
    | Cancel.
  (* Single outstanding write. No packet is visible to the store before
     the final acknowledged payload. A terminal result ends the request. *)
  Fixpoint receive (prefix pending:packet) (trace:list beat) : outcome :=
    match pending with
    | [] => Commit prefix
    | b::bs =>
      match trace with
      | [] => Pending prefix pending
      | Hold::es => receive prefix pending es
      | Ack::es => receive (prefix ++ [b]) bs es
      | _ => Cancel
      end
    end.

  Theorem conserved p q es :
    match receive p q es with
    | Commit all => all = p ++ q
    | Pending sent todo => sent ++ todo = p ++ q /\ todo <> []
    | Cancel => True
    end.
  Proof.
    revert p q. induction es as [|e es IH]; intros p [|b bs]; cbn;
      try rewrite app_nil_r; auto; try (split; [reflexivity|discriminate]).
    destruct e; try exact I; [apply IH|].
    specialize (IH (p++[b]) bs). rewrite <- app_assoc in IH. exact IH.
  Qed.
  Lemma stall p b bs es : receive p (b::bs) (Hold::es) = receive p (b::bs) es.
  Proof. reflexivity. Qed.
  Lemma cancel p b bs es :
    receive p (b::bs) (Stop::es) = Cancel /\ receive p (b::bs) (Reset::es) = Cancel.
  Proof. auto. Qed.
  Fixpoint accepted (es:list beat) :=
    match es with
    | [] => 0 | Ack::tl => S (accepted tl) | Hold::tl => accepted tl | _ => 0
    end.
  Theorem exactly_once p q es :
    receive p q es = Commit (p ++ q) <-> length q <= accepted es.
  Proof.
    revert p q. induction es as [|e es IH]; intros p [|b bs]; cbn;
      try rewrite app_nil_r; try (split; [intro; lia|intro; reflexivity]);
      try (split; [discriminate|lia]).
    destruct e; cbn; try (split; [discriminate|lia]).
    - apply IH.
    - specialize (IH (p++[b]) bs). rewrite <- app_assoc in IH. cbn in IH.
      rewrite IH. lia.
  Qed.

  Section Store.
    Context {State:Type} (put: State -> packet -> State).
    Definition apply_result s out :=
      match out with Commit all => put s all | _ => s end.
    Theorem atomic s bytes es :
      apply_result s (receive [] bytes es) =
      if Nat.leb (length bytes) (accepted es) then put s bytes else s.
    Proof.
      destruct (Nat.leb_spec (length bytes) (accepted es)) as [L|L].
      - apply (exactly_once [] bytes es) in L. now rewrite L.
      - pose proof (conserved [] bytes es) as H.
        pose proof (exactly_once [] bytes es) as E.
        destruct (receive [] bytes es); try reflexivity.
        subst all. assert (K : length bytes <= accepted es) by (apply E; reflexivity). lia.
    Qed.
  End Store.

  (* Every byte of an admitted boot write lies outside both adjacent
     snapshot buffers. All comparisons here use unbounded integers. *)
  Open Scope N_scope.
  Definition permits base limit cap addr last :=
    (addr+last <? cap) && ((addr+last <? base) || (limit <=? addr)).
  Theorem excludes_snapshot base limit cap addr last i :
    permits base limit cap addr last = true -> i <= last ->
    addr+i < cap /\ ~ (base <= addr+i < limit).
  Proof.
    unfold permits. rewrite Bool.andb_true_iff, Bool.orb_true_iff, !N.ltb_lt, N.leb_le.
    lia.
  Qed.
  Theorem immutable_source base limit cap (m:N -> N) (data:N -> N) addr last :
    permits base limit cap addr last = true ->
    let after a := if (addr <=? a) && (a <=? addr+last) then data (a-addr) else m a in
    forall a, base <= a < limit -> after a = m a.
  Proof.
    cbv beta zeta. intros P a H. destruct ((addr <=? a) && (a <=? addr+last)) eqn:E; [|reflexivity].
    apply Bool.andb_true_iff in E. rewrite !N.leb_le in E.
    pose proof (excludes_snapshot _ _ _ _ _ (a-addr) P ltac:(lia)). lia.
  Qed.
End Transactions.
