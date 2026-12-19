(* SPDX-License-Identifier: Apache-2.0 *)
(* Tiny Tapeout 3x4 SKY130 template. Constants are in nanometres.
   The 43 signal positions are in the order of Format.ports. *)
From Sable Require Export NetNames.
From Coq Require Import List ZArith Bool.
Import ListNotations Contact GdsElement.
Module Pads.
  Local Open Scope uint63_scope.
  Definition signals : list int :=
    [143980;146740;141220;
     138460;135700;132940;130180;127420;124660;121900;119140;
     116380;113620;110860;108100;105340;102580;99820;97060;
     50140;47380;44620;41860;39100;36340;33580;30820;
     72220;69460;66700;63940;61180;58420;55660;52900;
     94300;91540;88780;86020;83260;80500;77740;74980].
  Record pad := Pad { pin:int; center:point; footprint:box }.
  Definition terminal i x y u v :=
    let a := bias+x in let b := bias+y in
    Pad i (a,b) (Box (a-u) (b-v) (a+u) (b+v)).
  Definition supply i a :=
    Exact.range 13 (fun j => terminal i (a+j*38870) 255680 800 253200).
  Definition expected :=
    supply 0 22380 ++ supply 1 19080 ++
    map (fun '(i,x) => terminal i x 510860 150 500)
      (List.combine (Sites.range 2 43) signals).
  Definition labelled := (point*Format.text)%type.
  Definition is_label p (l:labelled) :=
    let name := nth (Z.to_nat (to_Z (pin p))) Format.ports [] in
    (fst (center p) =? fst (fst l)) && (snd (center p) =? snd (fst l)) &&
    Format.equal name (snd l).
  Definition equal a b :=
    (left a =? left b) && (right a =? right b) &&
    (bottom a =? bottom b) && (top a =? top b).
  Definition check (marks:list box) (labels:list labelled) m4 :=
    Nat.eqb (List.length marks) 69 && Nat.eqb (List.length labels) 69 &&
    forallb (fun p => existsb (is_label p) labels &&
             existsb (equal (footprint p)) marks &&
             Clip.contained [footprint p] m4) expected.
  Definition terminals t :=
    map (fun p => Metal (footprint p) 6 6 0 (NetNames.wire t (pin p))) expected.
  Lemma template : List.length expected = 69%nat /\
    forallb (fun i => existsb (fun p => pin p =? i) expected) (Sites.range 0 45) = true.
  Proof. split; vm_compute; reflexivity. Qed.
  Theorem coverage marks labels m4 p :
    check marks labels m4 = true -> In p expected ->
    (exists l, In l labels /\ is_label p l = true) /\
    In (footprint p) marks /\
    forall x y, Manhattan.ink x y (footprint p) = true -> Clip.pixel x y m4 = true.
  Proof.
    unfold check. rewrite andb_true_iff,forallb_forall. intros [_ H] P.
    specialize (H p P). rewrite !andb_true_iff,!existsb_exists in H.
    destruct H as [[E [b [B L]]] C]. split; [exact E|]. split.
    - unfold equal in L. rewrite !andb_true_iff,!Uint63.eqb_spec in L.
      destruct (footprint p),b; cbn in L. destruct L as [[[-> ->] ->] ->]. exact B.
    - intros x y I. apply (Clip.contained_ok _ _ C). now rewrite Clip.singleton.
  Qed.
End Pads.
