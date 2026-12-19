(* SPDX-License-Identifier: Apache-2.0 *)
(* A bidirectional, rail-driven switch graph. Data inputs connect only to
   gates and reverse-biased protection diodes, checked at instantiation. *)
From Coq Require Import List Bool Lia PeanoNat Compare_dec.
Import ListNotations.
Module Switch.
  Definition node := nat.
  Inductive kind :=
    | Mos (gate : node) (high : bool)
    | Resistive
    | Reverse.
  Record device := Link { a : node; b : node; control : kind }.
  Definition graph := list device.
  Definition charge := node -> bool.
  Definition cube := list (option bool).
  Definition read (s:cube) i := nth i s None.
  Definition fits (x:charge) (s:cube) :=
    forall i v, read s i = Some v -> x i = v.
  Definition active (x:charge) d :=
    match control d with
    | Mos g p => Bool.eqb (x g) p
    | Resistive => true
    | Reverse => false
    end.
  Definition test (s:cube) (unknown:bool) d :=
    match control d with
    | Mos g p =>
        match read s g with Some v => Bool.eqb v p | None => unknown end
    | Resistive => true
    | Reverse => false
    end.
  Definition rail (p:bool) := if p then 1 else 0.
  Definition opposite p := rail (negb p).
  (* A path stops on reaching the opposite power rail. In particular a
     possible short in an unrelated branch cannot feed through a supply
     to turn a correct positive certificate into a spurious drive. *)
  Inductive path (g:graph) (x:charge) (p:bool) : node -> Prop :=
  | supply : path g x p (rail p)
  | forward d : In d g -> active x d = true ->
      a d <> opposite p -> path g x p (a d) -> path g x p (b d)
  | reverse d : In d g -> active x d = true ->
      b d <> opposite p -> path g x p (b d) -> path g x p (a d).
  Definition drives g x p i := path g x p i /\ ~ path g x (negb p) i.
  Definition isolated g x := forall p, ~ path g x p (opposite p).
  Definition floating g x i := forall p, ~ path g x p i.
  Definition contended g x i := path g x true i /\ path g x false i.

  Definition mem i (l:list node) := existsb (Nat.eqb i) l.
  Lemma mem_ok i l : mem i l = true <-> In i l.
  Proof.
    unfold mem. rewrite existsb_exists. split.
    - intros [j [J E]]. now apply Nat.eqb_eq in E; subst.
    - intro I. exists i. split; [exact I|apply Nat.eqb_refl].
  Qed.
  Definition reaches p i l := mem i l && negb (Nat.eqb i (opposite p)).
  Definition pass p en l d :=
    if (en d : bool) then
      if reaches p (a d) l then if mem (b d) l then l else b d::l
      else if reaches p (b d) l then if mem (a d) l then l else a d::l
           else l
    else l.
  Definition joined p l (i j:node) := negb (reaches p i l) || mem j l.
  Definition closed (g:graph) p en l :=
    forallb (fun d => negb (en d) ||
      (joined p l (a d) (b d) && joined p l (b d) (a d))) g.
  Fixpoint expand (fuel:nat) g p en (l:list node) :=
    match fuel with
    | O => l
    | S n =>
      let l' := fold_left (pass p en) g l in
      if Nat.eqb (length l') (length l) then l' else expand n g p en l'
    end.
  Definition search g p en := expand 5 g p en [rail p].
  Lemma pass_contains p en l d : incl l (pass p en l d).
  Proof.
    unfold pass. intros i I. repeat match goal with |- context[if ?x then _ else _] => destruct x end; simpl; auto.
  Qed.
  Section Closure.
    Variables (g:graph) (p:bool) (en:device -> bool).
    Lemma invariant (P:list node -> Prop)
      (step:forall d l, In d g -> P l -> P (pass p en l d))
      (init:P [rail p]) : P (search g p en).
    Proof.
      assert (sweep:forall ds l, incl ds g -> P l -> P (fold_left (pass p en) ds l)).
      { induction ds as [|d ds IH]; intros l H L; [exact L|].
        cbn. apply IH; [intros i I; apply H; right; exact I|].
        apply step; [apply H; now left|exact L]. }
      unfold search. generalize 5 as n. revert init. generalize [rail p] as l.
      intros l L n. revert l L. induction n; intros l L; [exact L|].
      cbn [expand]. destruct (Nat.eqb _ _); [|apply IHn]; now apply sweep.
    Qed.
    Lemma anchor : In (rail p) (search g p en).
    Proof.
      apply (invariant (In (rail p))); [|now left].
      intros d l _ H. now apply pass_contains.
    Qed.
    Lemma reached i l : reaches p i l = true -> In i l /\ i <> opposite p.
    Proof.
      unfold reaches. rewrite andb_true_iff, mem_ok, negb_true_iff,Nat.eqb_neq. auto.
    Qed.
    Lemma lower x (H:forall d, en d = true -> active x d = true) i :
      mem i (search g p en) = true -> path g x p i.
    Proof.
      rewrite mem_ok. revert i.
      refine (invariant (fun l => forall i, In i l -> path g x p i) _ _).
      - intros d l I L j. unfold pass. destruct (en d) eqn:E; [|apply L].
        destruct (reaches p (a d) l) eqn:A.
        + destruct (mem (b d) l); [apply L|].
          intros [<-|J]; [|auto]. apply reached in A as [K N].
          apply (forward _ _ _ d); auto.
        + destruct (reaches p (b d) l) eqn:B; [|apply L].
          destruct (mem (a d) l); [apply L|].
          intros [<-|J]; [|auto]. apply reached in B as [K N].
          apply (reverse _ _ _ d); auto.
      - intros i [<-|F]; [constructor|contradiction].
    Qed.
    Lemma region l (A0:In (rail p) l) x (H:forall d, active x d = true -> en d = true) i :
      closed g p en l = true ->
      path g x p i -> mem i l = true.
    Proof.
      intros C P. unfold closed in C. rewrite forallb_forall in C.
      induction P; [apply mem_ok; exact A0| |].
      all: specialize (C d H0); rewrite (H _ H1) in C;
        cbn [negb orb] in C; apply andb_true_iff in C as [A B].
      - unfold joined,reaches in A. apply Nat.eqb_neq in H2.
        now rewrite IHP,H2 in A.
      - unfold joined,reaches in B. apply Nat.eqb_neq in H2.
        now rewrite IHP,H2 in B.
    Qed.
    Lemma upper x (H:forall d, active x d = true -> en d = true) i :
      closed g p en (search g p en) = true ->
      path g x p i -> mem i (search g p en) = true.
    Proof. exact (region _ anchor x H i). Qed.
  End Closure.
  Definition must g s p := search g p (test s false).
  Definition may g s p :=
    let l := search g p (test s true) in
    if closed g p (test s true) l then Some l else None.
  Definition possible (l:option (list node)) i :=
    match l with Some r => mem i r | None => true end.
  Lemma must_ok g s x p i : fits x s -> mem i (must g s p) = true -> path g x p i.
  Proof.
    intros X. apply lower. intros d. unfold test,active.
    destruct (control d) as [j b| |]; auto.
    destruct (read s j) as [v|] eqn:E; [now rewrite (X _ _ E)|discriminate].
  Qed.
  Lemma may_ok g s x p i : fits x s -> path g x p i -> possible (may g s p) i = true.
  Proof.
    intros X H. unfold may. destruct (closed _ _ _ _) eqn:C; [|reflexivity].
    cbn [possible]. eapply upper; [|exact C|exact H].
    intros d. unfold test,active. destruct (control d) as [j b| |]; auto.
    destruct (read s j) as [v|] eqn:E; [now rewrite (X _ _ E)|auto].
  Qed.
  Definition resolve (g:graph) s :=
    let low := must g s false in let high := must g s true in
    let pos := may g s true in let neg := may g s false in
    fun i => if mem i low && negb (possible pos i) then Some false
             else if mem i high && negb (possible neg i) then Some true
                  else None.
  Lemma resolve_ok g s x i u :
    fits x s -> resolve g s i = Some u -> drives g x u i.
  Proof.
    intros X. unfold resolve.
    destruct (mem i (must g s false) && _) eqn:L.
    - intro H. injection H as <-. apply andb_true_iff in L as [A B].
      split; [exact (must_ok _ _ _ _ _ X A)|]. intro E.
      apply negb_true_iff in B. cbn [negb] in E. now rewrite (may_ok _ _ _ _ _ X E) in B.
    - destruct (mem i (must g s true) && _) eqn:R; [|discriminate].
      intro H. injection H as <-. apply andb_true_iff in R as [A B].
      split; [exact (must_ok _ _ _ _ _ X A)|]. intro E.
      apply negb_true_iff in B. cbn [negb] in E. now rewrite (may_ok _ _ _ _ _ X E) in B.
  Qed.
  Definition safe g s :=
    negb (possible (may g s false) 1) && negb (possible (may g s true) 0).
  Lemma safe_ok g s x : fits x s -> safe g s = true -> isolated g x.
  Proof.
    intros X H. unfold safe in H. rewrite andb_true_iff,!negb_true_iff in H.
    destruct H as [L R]. intros [|] P; apply (may_ok g _ _ _ _ X) in P;
      cbn [opposite rail negb] in *; congruence.
  Qed.

  (* A round samples the graph, permits either result on contention,
     updates each driven node and retains floating charge. Pins and
     nodes outside the selected delay class keep their value. *)
  Record network := Net { width : nat; devices : graph }.
  Definition mask := node -> bool.
  Definition enabled (net:network) (m:mask) i := (i <? width net) && m i.
  Definition permits g x i v :=
    (forall p, drives g x p i -> v = p) /\ (floating g x i -> v = x i).
  Definition round net m (x y:charge) :=
    forall i, if enabled net m i then permits (devices net) x i (y i)
              else y i = x i.
  Inductive ticks net m : nat -> charge -> charge -> Prop :=
  | idle x : ticks net m 0 x x
  | advance n x y z : round net m x y -> ticks net m n y z -> ticks net m (S n) x z.
  Definition tabulate {A:Type} n (f:node -> A) := map f (seq 0 n).
  Lemma read_tab n f i u :
    read (tabulate n f) i = Some u -> i < n /\ f i = Some u.
  Proof.
    unfold read,tabulate. destruct (lt_dec i n) as [L|L].
    - rewrite (@nth_indep _ _ _ _ (f 0)) by now rewrite map_length,seq_length.
      rewrite (map_nth f _ 0),seq_nth by assumption. auto.
    - rewrite nth_overflow by (rewrite map_length,seq_length; lia). discriminate.
  Qed.
  Lemma tab_fits n x f :
    (forall i u, i < n -> f i = Some u -> x i = u) -> fits x (tabulate n f).
  Proof. intros H i u E. apply read_tab in E. destruct E. now apply H. Qed.
  Definition propagate net m s :=
    let drive := resolve (devices net) s in
    tabulate (width net) (fun i => if (m i : bool) then drive i else read s i).
  Fixpoint settle net m k s :=
    match k with 0 => s | S k => settle net m k (propagate net m s) end.
  Lemma one_round net m s x y :
    fits x s -> round net m x y -> fits y (propagate net m s).
  Proof.
    intros X Y. apply tab_fits. intros i u I U.
    specialize (Y i). unfold enabled in Y.
    apply Nat.ltb_lt in I. rewrite I in Y. destruct (m i); simpl in Y.
    - exact ((proj1 Y) _ (resolve_ok _ _ _ _ _ X U)).
    - rewrite Y. exact (X i u U).
  Qed.
  Theorem settling net m k x y s : fits x s -> ticks net m k x y ->
    fits y (settle net m k s).
  Proof.
    intros X H. revert s X. induction H; intros s X; [exact X|].
    cbn [settle]. apply IHticks. exact (one_round _ _ _ _ _ X H).
  Qed.
End Switch.
