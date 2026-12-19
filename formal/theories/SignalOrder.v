(* SPDX-License-Identifier: Apache-2.0 *)
(* Eliminate the order in which the gate evaluator visits the cells.
   A settled assignment satisfies local equations, with no schedule.
   The checker proves it exists and has unique observable signals. *)
From Sable Require Export Powered.
From Coq Require Import List Bool Lia Uint63.
Import ListNotations CellLogic.
Module SignalOrder.
  Local Open Scope uint63_scope.
  Definition levels:=int->bool.
  Definition plane:=PArray.array bool.
  Definition sample (a:plane):levels:=PArray.get a.
  Definition satisfies (read s:levels) d:=match behavior d with
    | Passive=>True
    | Buffer=>s (dest d)=s (hd 0 (args d))
    | Combinational f=>s (dest d)=evaluate concrete (map s (args d)) f
    | Rising=>s (dest d)=read (slot d) end.
  Definition dependencies d:=match behavior d with
    | Passive|Rising=>[]
    | Buffer=>[hd 0 (args d)]
    | Combinational _=>args d end.
  Definition edge (a:plane) d:=
    forallb (sample a) (dependencies d) &&
    match behavior d with
    | Passive=>true
    | _=>(dest d <? PArray.length a) && negb (sample a (dest d)) end.
  Definition mark (a:plane) d:=match behavior d with
    | Passive=>a
    | _=>PArray.set a (dest d) true end.
  Fixpoint route (a:plane) ds:=match ds with
    | []=>Some a
    | d::ds=>if edge a d then route (mark a d) ds else None end.
  Definition extends (a:plane) (x y:levels):=forall i,sample a i=true -> x i=y i.
  Definition apply_one read:=update concrete read.
  Lemma grows a d:edge a d=true ->
    forall i,sample a i=true -> sample (mark a d) i=true.
  Proof.
    unfold edge,mark,sample. destruct (behavior d);[tauto|..].
    all:rewrite !andb_true_iff;intros [_ [_ B]] i I;
      rewrite PArray.get_set_other;[exact I|intro E;rewrite E,I in B;discriminate].
  Qed.
  Lemma length_mark a d:PArray.length (mark a d)=PArray.length a.
  Proof. unfold mark. destruct (behavior d);try reflexivity;apply PArray.length_set. Qed.
  Lemma length_update f a d:PArray.length (apply_one f a d)=PArray.length a.
  Proof. unfold apply_one,update. destruct (behavior d);try reflexivity;apply PArray.length_set. Qed.
  Lemma preserve a d f u:edge a d=true ->
    extends a (sample u) (sample (apply_one f u d)).
  Proof.
    unfold edge,extends,mark,sample,apply_one,update,write. destruct (behavior d);[auto|..].
    all:rewrite !andb_true_iff;intros [_ [_ B]] i I;
      rewrite PArray.get_set_other;[reflexivity|intro E;rewrite E,I in B;discriminate].
  Qed.
  Lemma at_write a i (u:plane) y x:
    PArray.length a=PArray.length u -> (i <? PArray.length a)=true ->
    extends a (sample u) y ->
    (extends (PArray.set a i true) (sample (PArray.set u i x)) y <-> y i=x).
  Proof.
    unfold extends,sample. intros L B H. split.
    - intro K. specialize (K i (PArray.get_set_same _ _ _ _ B)).
      rewrite PArray.get_set_same in K by now rewrite <-L. symmetry;exact K.
    - intros E j I. destruct (Uint63.eq_dec i j) as [<-|N].
      + rewrite PArray.get_set_same by now rewrite <-L. symmetry;exact E.
      + rewrite PArray.get_set_other by exact N. apply H.
        now rewrite PArray.get_set_other in I by exact N.
  Qed.
  Lemma exact a d f u s:edge a d=true -> PArray.length a=PArray.length u ->
    extends a (sample u) s ->
    (extends (mark a d) (sample (apply_one f u d)) s <-> satisfies f s d).
  Proof.
    intros C L A. unfold edge in C. apply andb_true_iff in C as [D E].
    pose proof (fun i I=>A i (proj1 (forallb_forall _ _) D i I)) as Y.
    unfold mark,apply_one,update,write,satisfies. unfold dependencies in Y.
    destruct (behavior d) eqn:B;[tauto|..].
    all:apply andb_true_iff in E as [H _];rewrite (at_write _ _ _ _ _ L H A).
    - rewrite <-(Y _ (or_introl eq_refl)). reflexivity.
    - reflexivity.
    - assert (M:map (PArray.get u) (args d)=map s (args d)) by (apply map_ext_in,Y).
      now rewrite M.
  Qed.
  Definition solve f ds u:=sample (fold_left (apply_one f) ds u).
  Lemma sweep f ds a b u:route a ds=Some b -> PArray.length a=PArray.length u ->
    extends a (sample u) (solve f ds u) /\ Forall (satisfies f (solve f ds u)) ds /\
    forall s,extends a (sample u) s -> Forall (satisfies f s) ds -> extends b (solve f ds u) s.
  Proof.
    revert a b u. induction ds as [|d ds IH];intros a b u R L.
    - cbn [route] in R. injection R as <-. split;[intros i _;reflexivity|].
      split;[constructor|intros s H _;exact H].
    - cbn [route] in R. destruct (edge a d) eqn:E;[|discriminate].
      destruct (IH _ _ (apply_one f u d) R ltac:(now rewrite length_mark,length_update))
        as [M [S K]]. unfold solve. cbn [fold_left].
      assert (P:extends a (sample u) (solve f ds (apply_one f u d))).
      { intros i I. rewrite (preserve _ _ f u E i I). exact (M i (grows _ _ E i I)). }
      split;[exact P|]. split.
      + constructor;[|exact S]. exact (proj1 (exact a d f u _ E L P) M).
      + intros s J T. inversion T as [|? ? D W];subst.
        exact (K s (proj2 (exact _ _ f _ _ E L J) D) W).
  Qed.
  Definition blank (p:Powered.program):=PArray.make (Powered.capacity p) false.
  Definition initial p:=PArray.set (PArray.set (blank p) 0 true) 2 true.
  Definition fixed (s:levels):=s 0=false /\ s 2=false.
  Lemma start p s:fixed s -> extends (initial p) (sample (blank p)) s.
  Proof.
    intros [X Y] i I. unfold initial,sample,blank in I. unfold sample,blank. rewrite PArray.get_make.
    destruct (Uint63.eq_dec 2 i) as [<-|E];[symmetry;exact Y|].
    rewrite PArray.get_set_other in I by exact E.
    destruct (Uint63.eq_dec 0 i) as [<-|D];[symmetry;exact X|].
    rewrite PArray.get_set_other,PArray.get_make in I by assumption. discriminate.
  Qed.
  Definition ready b d:=forallb (sample b) (args d) && sample b (dest d).
  Definition check p:=(0 <? PArray.length (blank p)) && (2 <? PArray.length (blank p)) &&
    match route (initial p) (Powered.instructions p) with
    | Some b=>forallb (ready b) (Powered.instructions p) && forallb (sample b) (Powered.endpoints p)
    | None=>false end.
  Definition observed p (x y:levels):=
    (forall i,In i (Powered.endpoints p) -> x i=y i) /\
    (forall d,In d (Powered.instructions p) -> x (dest d)=y (dest d) /\
      forall i,In i (args d) -> x i=y i).
  Definition equilibrium p f s:=fixed s /\ Forall (satisfies f s) (Powered.instructions p).
  Definition solution p f:=solve f (Powered.instructions p) (blank p).
  Theorem ordered p:check p=true -> forall f,
    equilibrium p f (solution p f) /\
    forall s,equilibrium p f s -> observed p (solution p f) s.
  Proof.
    unfold check. rewrite !andb_true_iff. intros [[A B] H] f.
    destruct (route _ _) as [b|] eqn:R;[|discriminate].
    apply andb_true_iff in H as [D O].
    destruct (sweep f _ _ _ (blank p) R ltac:(unfold initial;now rewrite !PArray.length_set)) as [I [J K]].
    split.
    - split;[|exact J]. unfold fixed,solution. split.
      + rewrite <-(I 0).
        * unfold sample,blank. now rewrite PArray.get_make.
        * unfold initial,sample. rewrite PArray.get_set_other by (intro J0;change (2=0) in J0;apply (f_equal to_Z) in J0;discriminate).
          apply PArray.get_set_same,A.
      + rewrite <-(I 2).
        * unfold sample,blank. now rewrite PArray.get_make.
        * unfold initial,sample. apply PArray.get_set_same. now rewrite PArray.length_set.
    - intros s [X Y]. specialize (K s (start _ _ X) Y). split.
      + intros i M. exact (K i (proj1 (forallb_forall _ _) O _ M)).
      + intros d M. pose proof (proj1 (forallb_forall _ _) D _ M) as E.
        apply andb_true_iff in E as [U V]. split;[apply K,V|].
        intros i N. exact (K i (proj1 (forallb_forall _ _) U _ N)).
  Qed.
End SignalOrder.
