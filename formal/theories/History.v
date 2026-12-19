(* SPDX-License-Identifier: Apache-2.0 *)
(* Physical representation of the current function's suspended labels.
   Slots below FP and BP belong to the caller chain. *)
From Sable Require Export Display.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module History.
  Local Open Scope N_scope.
  Definition len {A} (xs:list A):=N.of_nat (length xs).
  Lemma len_app {A} (xs ys:list A) : len (xs++ys)=len xs+len ys.
  Proof. unfold len. now rewrite app_length,Nat2N.inj_add. Qed.
  Lemma cons {A} x (xs:list A) : len (x::xs)=1+len xs.
  Proof. unfold len. cbn [length]. rewrite Nat2N.inj_succ. lia. Qed.
  Fixpoint outer ls := match ls with []=>[]|l::ls=>saved l++outer ls end.
  Lemma outer_app xs ys : outer (xs++ys)=outer xs++outer ys.
  Proof. induction xs;[reflexivity|]. cbn [outer app]. now rewrite IHxs,app_assoc. Qed.
  Definition base s f ls:=anchor s f+len (outer ls).
  Lemma base_nil s f : base s f []=anchor s f.
  Proof. unfold base. apply N.add_0_r. Qed.
  Lemma base_cons s f l ls : base s f (l::ls)=base s f ls+len (saved l).
  Proof. unfold base. cbn [outer]. rewrite len_app. lia. Qed.
  Lemma base_app s f first last :
    base s f (first++last)=base s f last+len (outer first).
  Proof. unfold base. rewrite outer_app,len_app. lia. Qed.
  Definition entry l h:=Records.label (Reader.pc (dest l)) h (looping l) (B.result (target l)).
  Fixpoint entries m b i ls :=
    match ls with
    | []=>True
    | l::tail=>Snapshot.get m 3 (i+len tail)=Some (entry l (b+len (outer ls))) /\
               entries m b i tail
    end.
  Record stored m (s:file) f ls : Prop := {
    locals:Variables.locals m s (anchor s f) f;
    floor:0 < s BP;
    depth:s CP=s BP+len ls;
    labels:entries m (anchor s f) (s BP) ls;
    values:Operands.stack m (base s f ls) (outer ls)
  }.
  Lemma live m s f ls : stored m s f ls -> World.live m s f (base s f ls).
  Proof. intro H. split;[exact (locals _ _ _ _ H)|unfold base;lia]. Qed.
  Lemma stack m h xs ys :
    Operands.stack m (h+len xs) (xs++ys) <->
    Operands.stack m (h+len xs) xs /\ Operands.stack m h ys.
  Proof.
    induction xs as [|x xs IH].
    - change (Operands.stack m (h+0) ys <-> True /\ Operands.stack m h ys).
      rewrite N.add_0_r. tauto.
    - rewrite cons. cbn [Operands.stack app]. replace (h+(1+len xs)-1) with (h+len xs) by lia.
      rewrite IH. tauto.
  Qed.
  Lemma stack_agree m out h vs :
    Operands.stack m h vs ->
    (forall i,i<h -> h<=i+len vs -> Snapshot.get out 2 i=Snapshot.get m 2 i) ->
    Operands.stack out h vs.
  Proof.
    revert h. induction vs as [|v vs IH];intros h Q K;[exact I|].
    rewrite cons in K. destruct Q as [H [V R]]. split;[exact H|].
    split;[now rewrite K by lia|]. eapply IH;[exact R|]. intros. apply K;lia.
  Qed.
  Lemma entries_agree m out b i ls :
    entries m b i ls ->
    (forall j,i<=j<i+len ls -> Snapshot.get out 3 j=Snapshot.get m 3 j) ->
    entries out b i ls.
  Proof.
    induction ls as [|l ls IH];intros H K;[exact I|].
    rewrite cons in K. destruct H as [V Q]. split.
    - rewrite K by lia. exact V.
    - apply IH;[exact Q|]. intros. apply K;lia.
  Qed.
  Lemma move m out s t f ls :
    stored m s f ls -> t FP=s FP -> t BP=s BP -> t CP=s CP ->
    (forall j,j < s CP -> Snapshot.get out 3 j=Snapshot.get m 3 j) ->
    (forall j,j<base s f ls -> Snapshot.get out 2 j=Snapshot.get m 2 j) ->
    stored out t f ls.
  Proof.
    intros H F P C G V. destruct H as [L B D A R].
    assert (K:anchor t f=anchor s f) by (unfold anchor;now rewrite F).
    constructor.
    - unfold Variables.locals,anchor. rewrite F. split;[reflexivity|].
      intros j x E. pose proof (Variables.present _ _ _ E) as J. unfold Variables.indexed in J.
      rewrite V by (unfold base,anchor;lia). exact (proj2 L _ _ E).
    - lia.
    - lia.
    - rewrite K,P. apply (entries_agree _ _ _ _ _ A). intros. apply G;lia.
    - unfold base. rewrite K. eapply stack_agree;[exact R|]. auto.
  Qed.

  Lemma base_same s t f g ls : t FP=s FP -> shape f g ->
    base t g ls=base s f ls.
  Proof. intros F K. unfold base. now rewrite (anchor_shape _ _ _ _ F K). Qed.
  Lemma survives m out s t f g ls :
    stored m s f ls -> t FP=s FP -> t BP=s BP -> t CP=s CP ->
    shape f g -> Variables.locals out t (anchor t g) g ->
    preserved m out s f (base s f ls) -> stored out t g ls.
  Proof.
    intros [L B D A R] F P C K U [G V].
    pose proof (anchor_shape _ _ _ _ F K) as H. constructor;try assumption;try lia.
    - rewrite H,P. apply (entries_agree _ _ _ _ _ A). auto.
    - rewrite (base_same _ _ _ _ _ F K). apply (stack_agree _ _ _ _ R).
      unfold base in V |- *. intros. apply V. right. lia.
  Qed.
  Lemma append m s t f l ls :
    stored m s f ls -> t FP=s FP -> t BP=s BP -> t CP=s CP+1 ->
    Operands.stack m (base s f (l::ls)) (saved l) ->
    stored (Snapshot.put m 3 (s CP) (entry l (base s f (l::ls)))) t f (l::ls).
  Proof.
    intros [L B D A R] F P C K.
    pose proof (anchor_shape s t f f F eq_refl) as E.
    constructor.
    - unfold Variables.locals,anchor. rewrite F. split;[reflexivity|].
      intros j x J. exact (proj2 L _ _ J).
    - lia.
    - rewrite cons. lia.
    - rewrite P,E. split.
      + rewrite <-D. apply Snapshot.written.
      + apply (entries_agree _ _ _ _ _ A). intros. apply Snapshot.distinct. lia.
    - rewrite (base_same _ _ _ _ _ F eq_refl).
      eapply (stack_agree m);[|reflexivity].
      rewrite base_cons in K |- *. cbn [outer]. apply stack. now split.
  Qed.
  Lemma remove m s f l ls :
    stored m s f (l::ls) ->
    Snapshot.get m 3 (s CP-1)=Some (entry l (base s f (l::ls))) /\
    Operands.stack m (base s f (l::ls)) (saved l) /\
    entries m (anchor s f) (s BP) ls /\ Operands.stack m (base s f ls) (outer ls).
  Proof.
    intros [L B D [U V] R]. rewrite cons in D.
    split;[replace (s CP-1) with (s BP+len ls) by lia;exact U|].
    rewrite base_cons in R |- *. cbn [outer] in R. apply stack in R. tauto.
  Qed.
  Lemma older m s f first ls :
    stored m s f (first++ls) ->
    entries m (anchor s f) (s BP) ls /\ Operands.stack m (base s f ls) (outer ls).
  Proof.
    intros [_ _ _ E R].
    split.
    - clear R. induction first;[assumption|]. apply IHfirst. exact (proj2 E).
    - rewrite base_app,outer_app in R. now apply stack in R.
  Qed.
  Lemma head m s f first l ls :
    stored m s f (first++l::ls) ->
    Snapshot.get m 3 (s CP-1-len first)=Some (entry l (base s f (l::ls))).
  Proof.
    intro H. destruct (older m s f first _ H) as [[X _] _].
    pose proof (depth _ _ _ _ H) as C. rewrite len_app,cons in C.
    replace (s CP-1-len first) with (s BP+len ls) by lia. exact X.
  Qed.

  Lemma restore m out s t f first ls :
    stored m s f (first++ls) ->
    t FP=s FP -> t BP=s BP -> t CP=s BP+len ls ->
    (forall j,j < t CP -> Snapshot.get out 3 j=Snapshot.get m 3 j) ->
    (forall j,j<base s f ls -> Snapshot.get out 2 j=Snapshot.get m 2 j) ->
    stored out t f ls.
  Proof.
    intros H F P C G V. destruct (older _ _ _ _ _ H) as [A R].
    destruct H as [L B D _ _].
    pose proof (anchor_shape s t f f F eq_refl) as E. constructor.
    - unfold Variables.locals,anchor. rewrite F. split;[reflexivity|].
      intros j x J. pose proof (Variables.present _ _ _ J) as I. unfold Variables.indexed in I.
      rewrite V by (unfold base,anchor;lia). exact (proj2 L _ _ J).
    - lia.
    - lia.
    - rewrite E,P. apply (entries_agree _ _ _ _ _ A). intros. apply G;lia.
    - rewrite (base_same _ _ _ _ _ F eq_refl). eapply stack_agree;[exact R|]. auto.
  Qed.
  Lemma expand rom mut m s f first ls vs n t b ph :
    stored m s f (first++ls) ->
    StackPut.pending rom mut m s (base s f (first++ls)) vs n t b ph ->
    StackPut.pending rom mut m s (base s f ls) (vs++outer first) n t b ph.
  Proof.
    intros H [Q N K X Y Z0 B V]. rewrite base_app in B.
    constructor;try assumption.
    - change (t SP=base s f ls + len (vs++outer first)). rewrite len_app. unfold len in *. lia.
    - rewrite B. apply stack. split;[now rewrite B in V|].
      pose proof (values _ _ _ _ H) as D. rewrite base_app,outer_app in D.
      exact (proj1 (proj1 (stack _ _ _ _) D)).
  Qed.
End History.
