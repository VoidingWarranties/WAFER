(* SPDX-License-Identifier: Apache-2.0 *)
(* Request-level protection. End addresses use mathematical integers,
   including for the last multi-byte access below 2^32. *)
From Sable Require Export Restriction.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral.
Module Protection.
  Local Open Scope N_scope.
  Definition low:=1200.
  Definition limit:=2098352.
  Definition memory:=8388608.
  Definition code:=11304.
  Definition functions:=28.
  Definition globals:=5.
  Definition range a n:=a+N.of_nat n.
  Definition clear_bytes a n:=(range a n<=?low) || (limit<=?a).
  Definition width_ok n:= (n=?1) || (n=?2) || (n=?4) || (n=?8).
  Definition allowed boot wr q :=
    let a:=address q in let n:=N.of_nat (size q) in
    let top:=a+n in let wide:=n=?8 in let rd:=negb wr in
    match region q with
    | 0=>if wr then negb boot && (n=?4) && (a=?1) else wide && (a<=?1)
    | 1=>rd && ((n=?1)||(n=?4)||wide) && (top<=?2^32) && (negb boot || (top<=?code))
    | 2=>wide && (a<?65535)
    | 3=>wide && (a<?32767)
    | 4=>width_ok n && (top<=?2^32) && (negb boot ||
        ((top<=?memory) && (rd || clear_bytes a (size q))))
    | 5=>wide && (negb boot || ((a<?globals) && (rd || (a=?0))))
    | 6=>rd && wide && (negb boot || (a<?functions))
    | 7=>negb boot && rd && (n=?4)
    | 8=>negb boot && rd && wide
    | 9=>rd && wide && (negb boot || (a<?code))
    | 10=>negb boot && wide
    | _=>false end.
  Definition limited {M} boot (io:port M) :=
    Port M (fun m q=>if allowed boot false q then read io m q else None)
      (fun m q v=>if allowed boot true q then write io m q v else None).
  Theorem extension {M} boot (io:port M) : PortExtension.extends (limited boot io) io id.
  Proof.
    constructor;intros m q;cbn [read write limited id];
      destruct (allowed _ _ _);auto;intros;discriminate.
  Qed.
  Lemma private q : allowed true true q=true ->
    region q=2 \/ region q=3 \/
    (region q=4 /\ range (address q) (size q)<=memory /\
      (range (address q) (size q)<=low \/ limit<=address q)) \/
    (region q=5 /\ address q=0).
  Proof.
    destruct q as [r a n f]. unfold allowed. cbn [region address size negb orb andb].
    destruct r as [|[[[u|u|]|[u|u|]|]|[[u|u|]|[u|u|]|]|]];try discriminate;auto.
    all: repeat match goal with
         | |- context [match ?u with xI _=>_|xO _=>_|xH=>_ end]=>destruct u;try discriminate
         end;cbn [andb orb negb];try discriminate;unfold clear_bytes,range;rewrite ?andb_true_iff,?orb_true_iff,?N.leb_le,?N.eqb_eq;
         intuition congruence.
  Qed.
  Definition sealed s r j :=
    r=0 \/ r=1 \/ 6<=r \/ (r=4 /\ low<=j<limit) \/ (r=5 /\ j<>Snapshot.global_key s 0).
  Definition frame s t:=forall r j,sealed s r j -> Snapshot.get t r j=Snapshot.get s r j.
  Lemma mapping s t:frame s t -> forall a,Snapshot.global_key t a=Snapshot.global_key s a.
  Proof. intro H. apply Snapshot.key_same. intro. apply H. unfold sealed. lia. Qed.
  Lemma other_globals s t:frame s t -> Snapshot.global_key s 0=0 ->
    forall j,j<>0 -> Snapshot.get t 5 j=Snapshot.get s 5 j.
  Proof. intros H X j L. apply H. unfold sealed. lia. Qed.
  Lemma trans s t u : frame s t -> frame t u -> frame s u.
  Proof.
    intros X Y r j E. rewrite Y;[now apply X|].
    unfold sealed. now rewrite (mapping _ _ X).
  Qed.
  Lemma write_ok code0 mut s q v t :
    write (limited true (Snapshot.closed code0 mut)) s q v=Some t -> frame s t.
  Proof.
    cbn [limited write]. destruct (allowed true true q) eqn:A;[|discriminate].
    apply private in A. destruct q as [x a n f]. cbn [region address size range] in A.
    destruct A as [->|[->|[[-> [H K]]|[-> ->]]]];
      cbn [Snapshot.closed write Snapshot.change region address size];
      match goal with |- context [if ?b then _ else _]=>destruct b;[|discriminate] end;
      intro E;injection E as <-;intros r j W;unfold sealed in W;
      first [apply Snapshot.distinct|apply Snapshot.untouched].
    all: unfold range in *;lia.
  Qed.
  Definition device code0 mut := limited true (Snapshot.closed code0 mut).
  Lemma beat code0 mut s l w a c r t fs :
    respond (device code0 mut) s l w=Some (Drive a c r t fs) -> frame s t.
  Proof.
    destruct w as [[x f] oe]. unfold respond.
    destruct ((oe=?252) && (x<?256));[|discriminate].
    destruct l as [|h flag p|q|[|b bs]|q p];cbv zeta.
    - unfold ack. repeat match goal with |- context [if ?u then _ else _]=>destruct u;try discriminate end;
        intro E;inversion E;subst;now intros i j B.
    - destruct (f=?4);[|discriminate]. unfold ack.
      match goal with |- context [if ?b then _ else _]=>destruct b end; intro E;inversion E;subst;now intros i j B.
    - destruct ((f=?20) && (x=?0));[|discriminate]. unfold begin_read,device,failed.
      cbn [limited read]. destruct (allowed true false q);[|intro E;inversion E;subst;now intros i j B].
      cbn [Snapshot.closed read]. destruct (Snapshot.fetch code0 s q) as [y|];cbn [option_map];
        [destruct (Wire.le (size q) y);[discriminate|]|];intro E;inversion E;subst;now intros i j B.
    - discriminate.
    - destruct ((f=?20) && (x=?0));[|discriminate]. intro E;inversion E;subst;now intros i j B.
    - destruct (f=?4);[|discriminate]. unfold put_byte,ack,failed. cbv zeta.
      match goal with |- context [if ?b then _ else _]=>destruct b end;[|intro E;inversion E;subst;now intros i j B].
      match goal with |-context [write ?io ?m ?q ?v]=>destruct (write io m q v) eqn:D end;
        intro E;inversion E;subst;[eapply write_ok;exact D|now intros i j B].
  Qed.
  Theorem prefix code0 mut s l trace n log t r :
    Fragments.prefix (device code0 mut) s l trace n log t r -> frame s t.
  Proof.
    intro P. induction P.
    - now intros i j B.
    - eapply trans;[eapply beat;exact H|exact IHP].
    - exact IHP.
  Qed.
  Theorem complete code0 mut s l trace z :
    Closed.conversation (device code0 mut) s l trace z -> frame s (Closed.state z).
  Proof.
    intro P. induction P.
    - now intros i j B.
    - eapply trans;[eapply beat;exact H|exact IHP].
    - exact IHP.
  Qed.
  Lemma snapshot s t off xs :
    frame s t -> low<=off -> off+N.of_nat (Datatypes.length xs)<=limit ->
    (forall j v,nth_error xs j=Some v -> Snapshot.data s 4 (off+N.of_nat j)=v) ->
    forall j v,nth_error xs j=Some v -> Snapshot.data t 4 (off+N.of_nat j)=v.
  Proof.
    intros H A B K j v V.
    assert (L:(j<Datatypes.length xs)%nat) by (apply nth_error_Some;congruence).
    unfold Snapshot.data. rewrite H;[exact (K _ _ V)|]. unfold sealed. lia.
  Qed.
  Example crossing : allowed true true (Command 4 1199 2 false)=false.
  Proof. reflexivity. Qed.
  Example last : allowed false true (Command 4 (2^32-8) 8 false)=true.
  Proof. reflexivity. Qed.
  Example wraps : allowed false true (Command 4 (2^32-7) 8 false)=false.
  Proof. reflexivity. Qed.
  Example cannot_call w a n f : allowed true w (Command 10 a n f)=false.
  Proof. reflexivity. Qed.
End Protection.
