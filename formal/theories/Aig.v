(* SPDX-License-Identifier: Apache-2.0 *)
(* An untrusted producer supplies a list of AND nodes. Inversion uses the
   low bit of an SMTCoq literal. Variables 0 and 1 are reserved. *)
From Sable Require Export Symbolic.
From SMTCoq Require Export State.
From Coq Require Export Uint63.
From Coq Require PArray.
From Coq Require Import List Bool Lia.
Import ListNotations Blast.

Module Aig.
  Local Open Scope uint63_scope.
  Record gate := AndGate { lhs:int; rhs:int; out:int }.
  Definition value := Lit.interp.
  Definition holds rho g := value rho (out g) =
      andb (value rho (lhs g)) (value rho (rhs g)).
  Definition sat rho gs := Forall (holds rho) gs.
  Definition represents (rho:Valuation.t) (u:option int) (x:bool) :=
    match u with Some v => value rho v = x | None => True end.

  Definition dictionary := PArray.array (list gate).
  Definition slot x y := ((x * 1000003) lxor (y * 7907)) land 262143.
  Definition store (d:dictionary) g :=
    let i := slot (lhs g) (rhs g) in PArray.set d i (g :: PArray.get d i).
  Definition index (gs:list gate) :=
    fold_left store gs (PArray.make 262144 []).
  Fixpoint find x y (gs:list gate) : option int :=
    match gs with
    | [] => None
    | g :: tl => if (x =? lhs g) && (y =? rhs g) then Some (out g)
                 else find x y tl
    end.
  Definition lookup (d:dictionary) x y := find x y (PArray.get d (slot x y)).
  Definition canonical (d:dictionary) x y :=
    if x <? y then lookup d x y else lookup d y x.
  Definition meet' (d:dictionary) x y :=
    if x =? 0 then Some y else if y =? 0 then Some x else
    if (x =? 1) || (y =? 1) || (x =? Lit.neg y) then Some 1 else
    if x =? y then Some x else canonical d x y.
  Definition algebra (d:dictionary) : Algebra (option int) :=
    {| k := fun b => Some (if b then 0 else 1);
       flip := option_map Lit.neg;
       meet := fun u v => match u,v with Some x,Some y => meet' d x y
                                        | _,_ => None end |}.

  Definition valid rho (d:dictionary) := forall i, sat rho (PArray.get d i).
  Lemma index_ok rho gs : sat rho gs -> valid rho (index gs).
  Proof.
    intro H. unfold index. assert (V : valid rho (PArray.make 262144 [])).
    { intro i. rewrite PArray.get_make. constructor. }
    revert V. generalize (PArray.make 262144 (@nil gate)).
    induction H as [|g l G L IH]; intros d V; [assumption|].
    cbn [fold_left]. apply IH. intro i. unfold store.
    case_eq (slot (lhs g) (rhs g) =? i); intro E.
    - apply Uint63.eqb_spec in E. rewrite E.
      case_eq (i <? PArray.length d); intro B.
      + rewrite PArray.get_set_same by exact B. constructor; [exact G|apply V].
      + rewrite PArray.get_out_of_bounds, PArray.default_set,
                <- (PArray.get_out_of_bounds _ d i B);
          [apply V|now rewrite PArray.length_set].
    - rewrite PArray.get_set_other; [apply V|]. intro H.
      apply Uint63.eqb_spec in H. congruence.
  Qed.
  Lemma find_ok rho x y gs :
    sat rho gs -> represents rho (find x y gs) (value rho x && value rho y).
  Proof.
    intro S. induction S; [exact I|]. cbn [find].
    case_eq ((x =? lhs x0) && (y =? rhs x0)); [|auto].
    rewrite andb_true_iff, !Uint63.eqb_spec. intros [-> ->]. exact H.
  Qed.
  Lemma meet_ok' rho d : Valuation.wf rho -> valid rho d ->
    forall x y, represents rho (meet' d x y) (value rho x && value rho y).
  Proof.
    intros W V x y.
    assert (A : value rho 0 = true) by exact (Lit.interp_true rho W).
    assert (B : value rho 1 = false).
    { change (value rho (Lit.neg 0) = false).
      unfold value in *. rewrite Lit.interp_neg,A. reflexivity. }
    unfold meet'. case_eq (x =? 0); [rewrite Uint63.eqb_spec; intros ->; now rewrite A|intro].
    case_eq (y =? 0); [rewrite Uint63.eqb_spec; intros ->; now rewrite A,andb_true_r|intro].
    case_eq ((x =? 1) || (y =? 1) || (x =? Lit.neg y)).
    - rewrite !orb_true_iff, !Uint63.eqb_spec. intros [[-> | ->] | ->]; cbn [represents];
        rewrite B; [reflexivity|now rewrite andb_false_r|].
      unfold value. rewrite Lit.interp_neg. now destruct (Lit.interp rho y).
    - intros _. case_eq (x =? y).
      + rewrite Uint63.eqb_spec. intros ->. now rewrite andb_diag.
      + intro. unfold canonical, lookup. destruct (x <? y);
          [|rewrite andb_comm]; apply find_ok,V.
  Qed.
  Theorem implements rho gs : Valuation.wf rho -> sat rho gs ->
      Sound (algebra (index gs)) (represents rho).
  Proof.
    intros W S. constructor.
    - intros []; [exact (Lit.interp_true rho W)|].
      change (Lit.interp rho (Lit.neg 0) = false).
      rewrite Lit.interp_neg. change (negb (Lit.interp rho Lit._true) = false).
      now rewrite (Lit.interp_true rho W).
    - intros [u|] x H; [|exact I]. cbn [represents] in H. rewrite <- H.
      apply Lit.interp_neg.
    - intros [u|] x [v|] y X Y; try exact I. cbn [represents] in X,Y.
      rewrite <- X, <- Y. apply meet_ok'; [exact W|now apply index_ok].
  Qed.

  (* A model exists for every assignment of the cut inputs. In particular,
     an inconsistent set of equations cannot be used to justify a match. *)
  Definition prior n l := Lit.blit l <=? n.
  Definition ordered_node n g :=
    (n <? Lit.blit (out g)) && prior n (lhs g) && prior n (rhs g).
  Fixpoint ordered n (gs:list gate) :=
    match gs with
    | [] => true
    | g :: gs => ordered_node n g && ordered (Lit.blit (out g)) gs
    end.
  Definition agrees n (rho base:Valuation.t) :=
    forall i, (i <=? n) = true -> rho i = base i.
  Lemma reads_agree n r b x :
    agrees n r b -> prior n x = true -> value r x = value b x.
  Proof. intros A X. apply Lit.interp_eq_compat, A, X. Qed.
  Lemma smaller i n m :
    (i <=? n) = true -> (n <? m) = true -> (i <=? m) = true /\ m <> i.
  Proof. rewrite !Uint63.leb_spec, Uint63.ltb_spec. intros H L. split; [lia|intros ->; lia]. Qed.
  Lemma agrees_step n m r b c :
    (n <? m) = true -> agrees m r b -> agrees n b c -> agrees n r c.
  Proof. intros H A B i I. rewrite A, B; [reflexivity|exact I|exact (proj1 (smaller i n m I H))]. Qed.
  Theorem realizable n gs : ordered n gs = true ->
    forall base, exists rho, sat rho gs /\ agrees n rho base.
  Proof.
    revert n. induction gs as [|g gs IH]; cbn [ordered]; intros n H base.
    - exists base. split; [constructor|intros i _; reflexivity].
    - unfold ordered_node in H. rewrite !andb_true_iff in H.
      destruct H as [[[M L] R] T].
      set (v := andb (value base (lhs g)) (value base (rhs g))).
      set (b := fun i => if Lit.blit (out g) =? i
                         then if Lit.is_pos (out g) then v else negb v
                         else base i).
      assert (B : agrees n b base).
      { intros i I. unfold b. destruct (Lit.blit (out g) =? i) eqn:E; [|reflexivity].
        now apply Uint63.eqb_spec, (proj2 (smaller _ _ _ I M)) in E. }
      destruct (IH _ T b) as [rho [S A]].
      pose proof (agrees_step _ _ _ _ _ M A B) as F.
      exists rho. split; [constructor; [|exact S]|exact F].
      unfold holds. rewrite (reads_agree _ _ _ _ F L), (reads_agree _ _ _ _ F R).
      unfold value, Lit.interp, Var.interp.
      rewrite A by (apply Uint63.leb_spec; lia).
      unfold b. rewrite Uint63.eqb_refl. destruct (Lit.is_pos (out g)); [reflexivity|].
      now rewrite negb_involutive.
  Qed.
  Lemma wf_agree n rho base :
    (1 <=? n) = true -> Valuation.wf base -> agrees n rho base -> Valuation.wf rho.
  Proof.
    intros L [T F] A. assert (Z : (0 <=? n) = true).
    { apply Uint63.leb_spec in L. apply Uint63.leb_spec.
      assert (K : (0 <=? 1) = true) by reflexivity. apply Uint63.leb_spec in K; lia. }
    split; unfold is_true in *; [rewrite A by exact Z | rewrite A by exact L]; assumption.
  Qed.
End Aig.
