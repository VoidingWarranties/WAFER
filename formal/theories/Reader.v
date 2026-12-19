(* SPDX-License-Identifier: Apache-2.0 *)
(* A bounded, total byte reader. Position is binary. There is no conversion
   of arithmetic constants or static offsets to unary naturals. *)
From Coq Require Import List NArith NArith.Nnat ZArith Bool Lia.
Import ListNotations.

Module Reader.
Local Open Scope N_scope.
Record cursor := at_byte { pc : N; rest : list N }.
Definition read (A : Type) := cursor -> option (A * cursor).
Definition ret {A} (x : A) : read A := fun s => Some (x,s).
Definition fail {A} : read A := fun _ => None.
Definition bind {A B} (p : read A) (f : A -> read B) : read B :=
  fun s => match p s with None => None | Some (x,t) => f x t end.
Notation "'let!' x ':=' p 'in' q" := (bind p (fun x => q))
  (at level 200, x binder, p at level 100, q at level 200, right associativity).
Definition check (b : bool) : read unit := if b then ret tt else fail.
Definition here : read N := fun s => Some (pc s,s).
Definition byte : read N := fun s =>
  match s.(rest) with
  | [] => None
  | x::xs => if x <? 256 then Some (x,at_byte (N.succ (pc s)) xs) else None
  end.
Definition expect (x : N) : read unit :=
  let! n := byte in check (n =? x).

Fixpoint many {A} (n : nat) (p : read A) : read (list A) :=
  match n with
  | O => ret []
  | S k => let! x := p in let! xs := many k p in ret (x::xs)
  end.

(* A final partial group contains either zeroes or copies of its sign bit.
   Check the range of the mathematical result at the requested width. *)
Fixpoint groups (signed : bool) (fuel : nat) : read Z :=
  match fuel with
  | O => fail
  | S k =>
    let! b := byte in
    if b <? 128 then
      ret (if signed && (64 <=? b) then (Z.of_N b - 128)%Z else Z.of_N b)
    else let! hi := groups signed k in
         ret (Z.of_N (b-128) + 128 * hi)%Z
  end.

Definition bounded (signed : bool) (width : N) (v : Z) : bool :=
  let d := (2 ^ Z.of_N (if signed then N.pred width else width))%Z in
  ((if signed then -d else 0) <=? v)%Z && (v <? d)%Z.
Definition leb (signed : bool) (width : N) : read Z :=
  let! v := groups signed (N.to_nat ((width+6)/7)) in
  let! _ := check (bounded signed width v) in ret v.
Definition u32 : read N := let! z := leb false 32 in ret (Z.to_N z).
Definition index : read nat :=
  let! n := u32 in let! _ := check (n <? 65536) in ret (N.to_nat n).
Definition vector {A} (p : read A) : read (list A) :=
  let! n := index in many n p.
Definition sized {A} (p : read A) : read A :=
  let! n := u32 in let! lo := here in let! x := p in let! hi := here in
  let! _ := check (hi =? lo+n) in ret x.
Definition section {A} (tag : N) (p : read A) : read A :=
  let! _ := expect tag in sized p.
Definition run {A} (p : read A) (bs : list N) : option A :=
  match p (at_byte 0 bs) with
  | Some (x, at_byte _ []) => Some x
  | _ => None
  end.

Definition advances {A} (p : read A) : Prop :=
  forall s x t, p s = Some (x,t) ->
    exists prefix, rest s = prefix ++ rest t /\ pc t = pc s + N.of_nat (length prefix).

Lemma ret_ok {A} (x:A) : advances (ret x).
Proof.
  intros s y t E. inversion E; subst. exists []. split; [reflexivity|simpl; lia].
Qed.
Lemma fail_ok {A} : advances (@fail A).
Proof. intros s y t E. discriminate. Qed.
Lemma check_ok b : advances (check b).
Proof. destruct b; [apply ret_ok|apply fail_ok]. Qed.
Lemma byte_ok : advances byte.
Proof.
  intros [n [|b bs]] x t E; cbn [byte rest] in E; [discriminate|].
  destruct (b <? 256); [|discriminate]. inversion E; subst.
  exists [x]. split; [reflexivity|simpl; lia].
Qed.

Lemma bind_ok {A B} (p : read A) (f : A -> read B) :
  advances p -> (forall a, advances (f a)) -> advances (bind p f).
Proof.
  intros P Q s y t E. unfold bind in E.
  destruct (p s) as [[a u]|] eqn:H; [|discriminate].
  destruct (P _ _ _ H) as [l [L N1]].
  destruct (Q _ _ _ _ E) as [r [R N2]].
  exists (l++r). rewrite app_length, Nat2N.inj_add, <- app_assoc, L, R. split; [reflexivity|lia].
Qed.

Lemma groups_ok sign fuel : advances (groups sign fuel).
Proof.
  induction fuel as [|k IH]; [apply fail_ok|].
  simpl. apply bind_ok; [apply byte_ok|]. intro b.
  destruct (b <? 128); [apply ret_ok|]. apply bind_ok; [exact IH|intros; apply ret_ok].
Qed.
Lemma leb_ok sign width : advances (leb sign width).
Proof.
  apply bind_ok; [apply groups_ok|]. intro v. apply bind_ok; [apply check_ok|intros; apply ret_ok].
Qed.
Lemma groups_length sign k s n t :
  groups sign k s = Some (n,t) ->
  pc s < pc t /\ pc t <= pc s + N.of_nat k.
Proof.
  revert s n t. induction k as [|k IH]; [discriminate|].
  intros [p [|b bs]] n t H; cbn [groups bind byte rest pc] in H; [discriminate|].
  unfold bind in H. cbn [byte rest pc] in H.
  destruct (b <? 256); [|discriminate].
  destruct (b <? 128).
  - inversion H; subst; cbn [pc]. rewrite Nat2N.inj_succ. lia.
  - destruct (groups sign k (at_byte (N.succ p) bs)) as [[z r]|] eqn:G; [|discriminate].
    inversion H; subst. specialize (IH _ _ _ G). cbn [pc] in *. rewrite Nat2N.inj_succ. lia.
Qed.
Lemma leb_width sign w s n t :
  leb sign w s = Some (n,t) ->
  pc s < pc t /\ pc t <= pc s + (w+6)/7 /\ bounded sign w n = true.
Proof.
  unfold leb, bind. destruct (groups sign _ s) as [[v p]|] eqn:G; [|discriminate].
  unfold check. destruct (bounded sign w v) eqn:B; [|discriminate].
  intro H. inversion H; subst. apply groups_length in G. rewrite N2Nat.id in G. tauto.
Qed.
End Reader.
