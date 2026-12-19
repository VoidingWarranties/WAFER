(* SPDX-License-Identifier: Apache-2.0 *)
(* Restricted binary GDSII. Stream coordinates are signed big-endian
   32-bit integers in nm. A small fixed translation keeps local master
   coordinates positive. Dereferences past the extent cannot advance the
   cursor to an accepted endpoint. *)
From Sable Require Export BlockFile.
From Coq Require Import List Bool String ZArith.
Import ListNotations Format. Export BlockFile.
Module GdsStream.
  Local Set Warnings "-abstract-large-number".
  Local Open Scope string_scope.
  Local Open Scope list_scope.
  Local Open Scope uint63_scope.
  Definition u16 f p := (octet f p << 8) lor octet f (p+1).
  Definition u32 f p := (u16 f p << 16) lor u16 f (p+2).
  Definition length f p := u16 f p.
  Definition code f p := u16 f (p+2).
  Definition data f p := u16 f (p+4).
  Definition next f p := p + length f p.
  Definition record f p tag sz := (code f p =? tag) && (length f p =? sz).
  Definition field f p tag := record f p tag 6.
  Definition marker f p tag := record f p tag 4.
  Definition number f p tag n := field f p tag && (data f p =? n).
  Definition variable f p tag :=
    let n := length f p in
    (code f p =? tag) && (6 <=? n) && (n <=? 256) && (n land 1 =? 0).
  Definition string_at f p :=
    let n := length f p in
    let size := if octet f (p+n-1) =? 0 then n-5 else n-4 in
    take f (p+4) (Z.to_nat (to_Z (size land 255))).
  Definition printable := forallb (fun b => (32 <=? b) && (b <=? 126)).
  Definition title := ascii "tt_um_wasm1_sable".
  Definition pdk := ascii "sky130_fd_sc_hd".
  Definition header f name :=
    let p := next f 34 in
    let dimensions := [62;65;137;55;75;198;167;240;57;68;184;47;160;155;90;84] in
    (limit f <? 1073741824) && (64 <=? limit f) &&
    BlockFile.exact f &&
    number f 0 2 3 && record f 6 258 28 && variable f 34 518 &&
    equal (string_at f 34) name && record f p 773 20 &&
    equal (take f (p+4) 16) dimensions.
  Definition start f := next f 34 + 20.
  Record span := Cell { name : text; entry : int; content : int; stop : int }.
  Definition id f p :=
    if record f p 1282 28 && variable f (p+28) 1542 then
      let key := string_at f (p+28) in
      if printable key then Some (key,next f (p+28)) else None
    else None.
  Fixpoint skip (fuel:nat) f p :=
    match fuel with
    | O => None
    | S n =>
      let l := length f p in let t := code f p in
      if t =? 1792 then if (l =? 4) && (p+4 <=? limit f) then Some (p+4) else None
      else if (2048 <=? t) && (4 <=? l) && (l land 1 =? 0) && (p+l <? limit f)
           then skip n f (p+l) else None
    end.
  Fixpoint library (fuel:nat) (chip:bool) (f:file) p acc :=
    match fuel with
    | O => None
    | S n =>
      if negb chip && (p+4 =? limit f) && marker f p 1024 then Some (acc,None)
      else match id f p with
      | None => None
      | Some (key,b) =>
        if chip && equal key title then
          let e := limit f - 4 in
          if (b <? e-4) && marker f (e-4) 1792 && marker f e 1024 then
            Some (acc,Some (Cell key (p+28) b e))
          else None
        else match skip 8192 f b with
          | Some e => library n chip f e (Cell key (p+28) b e::acc)
          | None => None
          end
      end
    end.
  Definition scan (chip:bool) f :=
    if header f (if chip then title else pdk)
    then library 512 chip f (start f) [] else None.
  Definition length_ok c := (entry c <? content c) && (content c <? stop c).
  Definition at_name n := find (fun c => equal (name c) n).
  Fixpoint equal_region (fuel:nat) f g x y :=
    match fuel with
    | O => true
    | S n => if octet f x =? octet g y then equal_region n f g (x+1) (y+1)
             else false
    end.
  Definition identical f g a b :=
    length_ok a && length_ok b &&
    (stop a-entry a =? stop b-entry b) &&
    equal_region (Z.to_nat (to_Z (stop a-entry a))) f g (entry a) (entry b).
  Definition reused f g refs c :=
    match at_name (name c) refs with
    | None => false
    | Some src => identical f g c src
    end.
  Fixpoint unique xs :=
    match xs with
    | [] => true
    | c::cs => match at_name (name c) cs with None => unique cs | _ => false end
    end.
  Definition checked f g :=
    match scan true f,scan false g with
    | Some (leaves,Some main),Some (refs,None) =>
      if unique refs && unique leaves && forallb (reused f g refs) leaves
      then Some (leaves,main) else None
    | _,_ => None
    end.
  Definition body f c := take f (entry c)
    (Z.to_nat (to_Z (stop c-entry c))).
  Lemma equal_bytes n f g x y :
    equal_region n f g x y = true -> take f x n = take g y n.
  Proof.
    revert x y. induction n; intros x y H; [reflexivity|].
    cbn [equal_region] in H. destruct (octet f x =? octet g y) eqn:E; [|discriminate].
    apply Uint63.eqb_spec in E. cbn [take]. f_equal; [exact E|now apply IHn].
  Qed.
  Lemma identical_ok f g c d :
    identical f g c d = true -> body f c = body g d.
  Proof.
    unfold identical,body. rewrite !andb_true_iff. intros [[[_ _] L] E].
    apply Uint63.eqb_spec in L. rewrite <- L. now apply equal_bytes.
  Qed.
  Theorem masters f g cs main : checked f g = Some (cs,main) ->
    exists refs,
      scan true f = Some (cs,Some main) /\ scan false g = Some (refs,None) /\
      unique refs = true /\ unique cs = true /\
      forall c, In c cs -> exists d, at_name (name c) refs = Some d /\ body f c = body g d.
  Proof.
    unfold checked. destruct (scan true f) as [[ls [u|]]|] eqn:F; try discriminate.
    destruct (scan false g) as [[refs [k|]]|] eqn:G; try discriminate.
    destruct (_ && _ && _) eqn:C; [|discriminate]. intro E. injection E as -> ->.
    rewrite !andb_true_iff,forallb_forall in C. destruct C as [[U V] A].
    exists refs. repeat split; try assumption. intros c I.
    specialize (A _ I). unfold reused in A. destruct (at_name _ _) as [d|]; [|discriminate].
    exists d. split; [reflexivity|now apply identical_ok].
  Qed.
End GdsStream.
