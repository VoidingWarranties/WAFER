(* SPDX-License-Identifier: Apache-2.0 *)
(* The grammar uses Unicode scalar ranges and minimum encoded values.
   The decision procedure uses only byte ranges, as the boot program does. *)
From Sable Require Export Consumption.
From Coq Require Import List NArith ZArith Bool Lia Strings.Byte.
Import ListNotations Reader Consumption.
Module Utf8.
  Local Open Scope N_scope.
  Definition two a b:=(a-192)*64+(b-128).
  Definition three a b c:=(a-224)*4096+(b-128)*64+(c-128).
  Definition four a b c d:=(a-240)*262144+(b-128)*4096+(c-128)*64+(d-128).
  Definition scalar n := n<=55295 \/ 57344<=n<=1114111.
  Definition cont b:=128<=b<=191.
  Inductive text:list N->Prop:=
    | nil : text []
    | short a xs : a<128 -> text xs -> text (a::xs)
    | pair a b xs : 192<=a<224 -> cont b -> 128<=two a b -> text xs -> text (a::b::xs)
    | triple a b c xs :
        224<=a<240 -> cont b -> cont c -> 2048<=three a b c ->
        scalar (three a b c) -> text xs -> text (a::b::c::xs)
    | quad a b c d xs :
        240<=a<248 -> cont b -> cont c -> cont d -> 65536<=four a b c d ->
        scalar (four a b c d) -> text xs -> text (a::b::c::d::xs).
  Definition follows b := (128 <=? b) && (b <? 192).
  Definition second a b :=
     (negb (a=?224) || (160 <=? b)) && (negb (a=?237) || (b <? 160)) &&
     (negb (a=?240) || (144 <=? b)) && (negb (a=?244) || (b <? 144)).
  Fixpoint valid (xs:list N) :=
    match xs with
    | []=>true
    | a::ys=>
      if a<?128 then valid ys
      else (194<=?a) && (a<=?244) &&
        match ys with
        | []=>false
        | b::zs=>follows b && second a b &&
          (if a<?224 then valid zs else
           match zs with
           | []=>false
           | c::us=>follows c &&
              (if a<?240 then valid us else
               match us with
               | []=>false
               | d::vs=>follows d && valid vs end)
           end)
        end
    end.
  Lemma next b : follows b=true <-> cont b.
  Proof. unfold follows,cont. rewrite andb_true_iff,N.leb_le,N.ltb_lt. lia. Qed.
  Lemma checked a b : second a b=true <->
      (a<>224 \/ 160<=b) /\ (a<>237 \/ b<160) /\ (a<>240 \/ 144<=b) /\ (a<>244 \/ b<144).
  Proof.
    unfold second. rewrite !andb_true_iff,!orb_true_iff,!negb_true_iff,!N.eqb_neq,!N.ltb_lt,!N.leb_le. tauto.
  Qed.
  Theorem sound xs : valid xs=true -> text xs.
  Proof.
    revert xs. fix IH 1. intros [|a ys];[intros;constructor|]. cbn [valid].
    destruct (N.ltb_spec a 128);[intro E;apply short;auto|].
    rewrite !andb_true_iff,!N.leb_le. intros [[L K] E].
    destruct ys as [|b zs];[discriminate|]. apply andb_true_iff in E as [Y E].
    apply andb_true_iff in Y as [B0 D]. apply next in B0. apply checked in D.
    destruct (N.ltb_spec a 224).
    { apply pair;[lia|exact B0|unfold two,cont in *;lia|now apply IH]. }
    destruct zs as [|c us];[discriminate|]. apply andb_true_iff in E as [C0 E]. apply next in C0.
    destruct (N.ltb_spec a 240).
    { apply triple;[lia|exact B0|exact C0| | |now apply IH];unfold scalar,three,cont in *;lia. }
    destruct us as [|d vs];[discriminate|]. apply andb_true_iff in E as [D0 E]. apply next in D0.
    apply quad;[lia|exact B0|exact C0|exact D0| | |now apply IH];unfold scalar,four,cont in *;lia.
  Qed.

  Theorem complete xs : text xs -> valid xs=true.
  Proof.
    intro T. induction T;cbn [valid];[reflexivity|now rewrite (proj2 (N.ltb_lt _ _) H)| | |].
    - rewrite (proj2 (N.ltb_ge a 128) ltac:(lia)),(proj2 (N.ltb_lt a 224) ltac:(lia)),IHT.
      rewrite !andb_true_iff,!N.leb_le,next,checked. unfold cont,two in *;lia.
    - rewrite (proj2 (N.ltb_ge a 128) ltac:(lia)),(proj2 (N.ltb_ge a 224) ltac:(lia)),
        (proj2 (N.ltb_lt a 240) ltac:(lia)),IHT.
      rewrite !andb_true_iff,!N.leb_le,!next,checked. unfold scalar,cont,three in *;lia.
    - rewrite (proj2 (N.ltb_ge a 128) ltac:(lia)),(proj2 (N.ltb_ge a 224) ltac:(lia)),
        (proj2 (N.ltb_ge a 240) ltac:(lia)),IHT.
      rewrite !andb_true_iff,!N.leb_le,!next,checked. unfold scalar,cont,four in *;lia.
  Qed.
  Definition octet : read Byte.byte :=
    let! b:=byte in match Byte.of_N b with Some v=>ret v|None=>Reader.fail end.
  Definition blob:=vector32 octet.
  Definition name := let! xs:=blob in let! _:=check (valid (map Byte.to_N xs)) in ret xs.
  Lemma octet_ok : advances octet.
  Proof. apply bind_ok;[apply byte_ok|]. intro x. destruct (Byte.of_N x);[apply ret_ok|apply fail_ok]. Qed.
  Lemma name_ok : advances name.
  Proof.
    apply bind_ok;[apply vector_ok,octet_ok|]. intro xs.
    apply bind_ok;[apply check_ok|intro;apply ret_ok].
  Qed.
  Lemma encoded a v b :
    octet a=Some (v,b) <-> byte a=Some (Byte.to_N v,b).
  Proof.
    unfold octet. rewrite then_read. split.
    - intros [x [c [E F]]]. destruct (Byte.of_N x) eqn:L;[|discriminate].
      inversion F;subst. now rewrite (@Byte.to_of_N _ _ L).
    - intro E. exists (Byte.to_N v),b. now rewrite Byte.of_to_N.
  Qed.
  Theorem names a xs b :
    name a=Some (xs,b) <-> blob a=Some (xs,b) /\ text (map Byte.to_N xs).
  Proof.
    unfold name. rewrite then_read. split.
    - intros [ys [c [E F]]]. apply then_read in F as [[] [d [K R]]].
      unfold check in K. destruct (valid _) eqn:V;[|discriminate].
      inversion K;inversion R;subst. split;[exact E|now apply sound].
    - intros [H T]. exists xs,b. split;[exact H|]. unfold check. now rewrite (complete _ T).
  Qed.
  Example boundaries :
    valid [0;127;194;128;223;191;224;160;128;237;159;191;238;128;128;239;191;191;
           240;144;128;128;244;143;191;191]=true /\
    map valid [[192;128];[193;191];[237;160;128];[240;143;191;191];[244;144;128;128];
               [245;128;128;128];[224;160];[128]]=repeat false 8.
  Proof. vm_compute. now split. Qed.
End Utf8.
