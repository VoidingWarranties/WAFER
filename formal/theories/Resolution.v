(* SPDX-License-Identifier: Apache-2.0 *)
(* Replay SMTCoq resolution on the Tseitin clauses of the exact graph.
   Primitive arrays replace the small pilot's tree-backed clause store.
   No LRAT parser, solver result, clause ordering or proof hint is trusted. *)
From Sable Require Export Aig.
From Coq Require Import List Bool ZArith.
Import ListNotations Aig.

Module Resolution.
  Local Open Scope uint63_scope.
  Record db := DB { clauses : PArray.array C.t; free : int }.
  Definition valid rho d := forall i, C.valid rho (PArray.get (clauses d) i).
  Definition start n := DB (PArray.make n C._true) 1.
  Definition push d c :=
    DB (PArray.set (clauses d) (free d) c) (free d + 1).
  Definition define d g :=
    let x := lhs g in let y := rhs g in let z := out g in
    push (push (push d [x;Lit.neg z]) [y;Lit.neg z]) [Lit.neg x;Lit.neg y;z].
  Definition formula gs bad n := push (fold_left define gs (start n)) [bad].
  Lemma taut rho : Valuation.wf rho -> C.valid rho C._true.
  Proof.
    intro W. unfold C.valid, C._true, C.interp. cbn [existsb].
    now rewrite (Lit.interp_true rho W).
  Qed.
  Lemma begin_ok rho n : Valuation.wf rho -> valid rho (start n).
  Proof. intros W i. cbn [start clauses]. rewrite PArray.get_make. now apply taut. Qed.
  Lemma push_ok rho d c : valid rho d -> C.valid rho c -> valid rho (push d c).
  Proof.
    intros V C i. cbn [push clauses].
    destruct (free d =? i) eqn:E.
    - apply Uint63.eqb_spec in E. rewrite E.
      case_eq (i <? PArray.length (clauses d)); intro B.
      + now rewrite PArray.get_set_same by exact B.
      + rewrite PArray.get_out_of_bounds, PArray.default_set,
                <- (PArray.get_out_of_bounds _ _ i B);
          [apply V|now rewrite PArray.length_set].
    - rewrite PArray.get_set_other; [apply V|]. intro H.
      apply Uint63.eqb_spec in H. congruence.
  Qed.
  Lemma define_ok rho d g :
    holds rho g -> valid rho d -> valid rho (define d g).
  Proof.
    unfold holds, value, define. intros E V.
    apply push_ok; [apply push_ok; [apply push_ok; [exact V|]|]|].
    all: unfold C.valid,C.interp; cbn [existsb]; rewrite !Lit.interp_neg,E;
      now destruct (Lit.interp rho (lhs g)), (Lit.interp rho (rhs g)).
  Qed.
  Lemma formula_ok rho gs bad n :
    Valuation.wf rho -> sat rho gs -> value rho bad = true -> valid rho (formula gs bad n).
  Proof.
    intros W S H. unfold formula. apply push_ok.
    - pose proof (begin_ok _ n W) as B. revert B. generalize (start n).
      induction S as [|g l G S IH]; intros d B; [exact B|].
      apply IH. now apply define_ok.
    - unfold C.valid,C.interp. cbn [existsb]. unfold value in H. now rewrite H.
  Qed.

  (* A chain starts with a clause number. Each subsequent nonzero
     number resolves that clause into the accumulator. Zero stores the
     result and begins a fresh chain. Unused slots are tautologies. *)
  Definition cursor := (db * option C.t)%type.
  Definition step (s:cursor) i : cursor :=
    let '(d,c) := s in
    if i =? 0 then
      match c with None => s | Some r => (push d r,None) end
    else
      let v := PArray.get (clauses d) i in
      (d,Some (match c with None => v | Some r => C.resolve v r end)).
  Definition invariant rho (s:cursor) : Prop :=
    valid rho (fst s) /\ match snd s with None => True | Some c => C.valid rho c end.
  Lemma step_ok rho s i :
    invariant rho s -> invariant rho (step s i).
  Proof.
    destruct s as [d [c|]]; intros [V C]; unfold step; destruct (i =? 0); split;
      try exact V; try exact I; try exact (V i); try exact (push_ok _ _ _ V C).
    exact (C.resolve_correct rho _ _ (V i) C).
  Qed.
  Definition word s w :=
    step (step (step s (w land 2097151)) ((w >> 21) land 2097151)) (w >> 42).
  Lemma word_ok rho s w :
    invariant rho s -> invariant rho (word s w).
  Proof. intro H. now apply step_ok,step_ok,step_ok. Qed.

  Section BinaryLoop.
    Context {T:Type} (f:T -> T).
    Fixpoint loop (count:positive) (x:T) : T :=
      match count with
      | xH => f x
      | xO p => loop p (loop p x)
      | xI p => f (loop p (loop p x))
      end.
    Lemma loop_ok (P:T -> Prop) (ok:forall x, P x -> P (f x)) count x :
      P x -> P (loop count x).
    Proof. revert x. induction count; cbn [loop]; auto. Qed.
  End BinaryLoop.
  Definition instruction (a:PArray.array int) (p:int*cursor) :=
    let '(i,s) := p in (i + 1, word s (PArray.get a i)).
  Definition block (s:cursor) (a:PArray.array int) : cursor :=
    match to_Z (PArray.length a) with
    | Z.pos n => snd (loop (instruction a) n (0,s))
    | _ => s
    end.
  Lemma block_ok rho s a :
    invariant rho s -> invariant rho (block s a).
  Proof.
    intro H. unfold block. destruct (to_Z (PArray.length a)); try assumption.
    apply (loop_ok (instruction a) (fun p => invariant rho (snd p))); [|exact H].
    intros [i t] E. apply word_ok. exact E.
  Qed.
  Record certificate := Cert {
    size : int;
    chunks : list (PArray.array int);
    conflict : int
  }.
  Definition check gs bad cert :=
    let d := formula gs bad (size cert) in
    let s := fold_left block (chunks cert) (d,None) in
    C.is_false (PArray.get (clauses (fst s)) (conflict cert)).
  Theorem sound gs bad cert :
    check gs bad cert = true ->
    forall rho, Valuation.wf rho -> sat rho gs -> value rho bad = false.
  Proof.
    intros E rho W S. destruct (value rho bad) eqn:H; [|reflexivity].
    pose proof (formula_ok _ _ _ (size cert) W S H) as F.
    assert (R : forall l s, invariant rho s -> invariant rho (fold_left block l s)).
    { induction l; intros s I; [exact I|]. apply IHl. now apply block_ok. }
    pose proof (proj1 (R (chunks cert) (formula gs bad (size cert),None)
                                       (conj F I)) (conflict cert)) as K.
    unfold check in E. unfold C.valid in K.
    destruct (PArray.get _ _) eqn:D; discriminate.
  Qed.
End Resolution.
