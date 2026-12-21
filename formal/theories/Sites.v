(* SPDX-License-Identifier: Apache-2.0 *)
(* Placement on the 3 by 4 Tiny Tapeout site grid. The long row rails
   meet like rails across alternating rows. Lower conductors are inset. *)
From WAFER Require Export LeafSummary.
From Coq Require Import List Bool ZArith Lia.
Import ListNotations GdsElement LeafSummary.

Module Sites.
  Local Open Scope uint63_scope.
  Definition die := Contact.Box bias bias (bias+508760) (bias+511360).
  Definition rows := 186.
  Definition pitch := 460.
  Definition height := 2720.
  Definition first := 6.
  Definition last := 1100.
  Definition start := bias + first * pitch.
  Definition stop := bias + last * pitch.
  Definition bottom := bias + height.
  Definition top := bias + (1+rows)*height.
  Definition columns := last-first.
  Record location := Put { mirror_x:bool; mirror_y:bool; pivot:point }.
  Definition place (flip:bool) offset extent := if flip then offset-extent else offset.
  Definition x a v := place (mirror_x a) (fst (pivot a)) (width v).
  Definition y a := place (mirror_y a) (snd (pivot a)) height.
  Definition col a v := (x a v - start)/pitch.
  Definition row a := (y a - bottom)/height.
  Definition legal a v :=
    let l := x a v in let b := y a in
    (0 <? width v) && (width v <=? 32768) && (width v mod pitch =? 0) &&
    (start <=? l) && (l <? stop) && (l+width v <=? stop) && ((l-start) mod pitch =? 0) &&
    (bottom <=? b) && (b <? top) && ((b-bottom) mod height =? 0) &&
    Bool.eqb (mirror_y a) (row a land 1 =? 1).
  Definition move (reflect:bool) p l h :=
    if reflect then (p+bias-h,p+bias-l) else (p+l-bias,p+h-bias).
  Definition transform a r :=
    let '(u,v) := move (mirror_x a) (fst (pivot a)) (Contact.left r) (Contact.right r) in
    let '(i,j) := move (mirror_y a) (snd (pivot a)) (Contact.bottom r) (Contact.top r) in
    Contact.Box u i v j.
  Definition range i n := Exact.range n (fun k => i+k).
  Definition blocks a v := range (row a * columns + col a v) (width v / pitch).
  Record grid := Grid { taken:PArray.array bool; tapped:PArray.array bool }.
  Definition count := rows * columns.
  Definition empty := Grid (PArray.make count false) (PArray.make rows false).
  Fixpoint occupy xs (bits:PArray.array bool) :=
    match xs with
    | [] => Some bits
    | i::xs => if (i <? PArray.length bits) && negb (PArray.get bits i) then
        occupy xs (PArray.set bits i true)
      else None
    end.
  Definition install a v g :=
    if legal a v then
      match occupy (blocks a v) (taken g) with
      | Some b => Some (Grid b (if taps v then PArray.set (tapped g) (row a) true else tapped g))
      | None => None
      end
    else None.
  Definition full g :=
    Connectivity.every (PArray.get (taken g)) (range 0 count) &&
    forallb (PArray.get (tapped g)) (range 0 rows).
  Lemma unchanged xs b c i :
    occupy xs b = Some c -> PArray.get b i = true -> PArray.get c i = true.
  Proof.
    revert b. induction xs as [|x xs IH]; intros b E H.
    - now injection E as <-.
    - cbn [occupy] in E. destruct (_ && _) eqn:A; [|discriminate].
      apply andb_true_iff in A as [L N]. apply (IH _ E).
      rewrite PArray.get_set_other; [exact H|].
      intro I. subst x. now rewrite H in N.
  Qed.
  Lemma claims xs b c : occupy xs b = Some c ->
    forall i, In i xs -> PArray.get b i = false /\ PArray.get c i = true.
  Proof.
    revert b. induction xs as [|x xs IH]; intros b E i I; [contradiction|].
    cbn [occupy] in E. destruct (_ && _) eqn:A; [|discriminate].
    apply andb_true_iff in A as [L N]. apply negb_true_iff in N.
    destruct I as [<-|I].
    - split; [exact N|]. apply (unchanged _ _ _ _ E). now apply PArray.get_set_same.
    - destruct (IH _ E i I) as [B C]. split; [|exact C].
      destruct (x =? i) eqn:Q.
      + apply Uint63.eqb_spec in Q. now subst.
      + now rewrite PArray.get_set_other in B by (intro; subst;now rewrite Uint63.eqb_refl in Q).
  Qed.
  Lemma fresh a v g h : install a v g = Some h ->
    legal a v = true /\
    (forall i, In i (blocks a v) -> PArray.get (taken g) i = false /\
                                     PArray.get (taken h) i = true) /\
    (forall i, PArray.get (taken g) i = true -> PArray.get (taken h) i = true).
  Proof.
    unfold install. destruct (legal a v) eqn:L; [|discriminate].
    destruct (occupy _ _) eqn:B; [|discriminate].
    injection 1 as <-. split; [reflexivity|]. split; [exact (claims _ _ _ B)|].
    intro i. exact (unchanged _ _ _ i B).
  Qed.
  Inductive extension : grid -> grid -> Prop :=
    | refl g : extension g g
    | add g h k a v : extension g h -> install a v h = Some k -> extension g k.
  Lemma later g h i : extension g h -> PArray.get (taken g) i = true ->
    PArray.get (taken h) i = true.
  Proof.
    intros E I. induction E; [exact I|].
    apply (proj2 (proj2 (fresh _ _ _ _ H))). now apply IHE.
  Qed.
  Theorem no_overlap a v b w g h k l :
    install a v g = Some h -> extension h k -> install b w k = Some l ->
    forall i, In i (blocks a v) -> ~ In i (blocks b w).
  Proof.
    intros A E B i I J.
    pose proof (later _ _ i E (proj2 (proj1 (proj2 (fresh _ _ _ _ A)) _ I))) as P.
    pose proof (proj1 (proj1 (proj2 (fresh _ _ _ _ B)) _ J)) as Q. congruence.
  Qed.
  Theorem occupied g : full g = true ->
    (forall i, In i (range 0 count) -> PArray.get (taken g) i = true) /\
    (forall i, In i (range 0 rows) -> PArray.get (tapped g) i = true).
  Proof.
    unfold full. rewrite andb_true_iff,forallb_forall. intros [A B].
    split; [exact (Connectivity.every_ok _ _ A)|exact B].
  Qed.
End Sites.
