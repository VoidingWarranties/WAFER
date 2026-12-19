(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolve every placed instance and map leaf node identifiers to
   schematic nets. Assigned top outputs are direct aliases. *)
From Sable Require Export Sites.
From Coq Require Import List ZArith Bool.
Import ListNotations Format CellLogic.

Module NetNames.
  Local Open Scope uint63_scope.
  Record table := Directory {
    size : int;
    labels : PArray.array text;
    cells : PArray.array row;
    alias : words;
    total : int;
    allowed : PArray.array bool;
    catalog : PArray.array LeafSummary.view
  }.
  Definition wire t i := 1 + (if i <? first then PArray.get (alias t) i else i).
  Definition stamp (v:LeafSummary.view) (r:row) :=
    let d := item r in
    (0 <? tag r) &&
    Nat.eqb (List.length (args d)) (List.length (inputs (LeafSummary.usage v))) &&
    match behavior d with
    | Passive => LeafSummary.driver v =? 0
    | _ => 2 <=? LeafSummary.driver v
    end.
  Definition ports (v:LeafSummary.view) :=
    let count := List.length (inputs (LeafSummary.usage v)) in
    map (fun i => 1 + Cut.code i) (seq 0 (2+count)) ++
    (if LeafSummary.driver v =? 0 then [] else [1+LeafSummary.driver v]).
  Definition visible v :=
    let ps := LeafSummary.geometry v in
    forallb (fun p => (0 <? Contact.terminal p) && (Contact.terminal p <? 32)) ps &&
    forallb (fun i => existsb (fun p => Contact.terminal p =? i) ps) (ports v).
  Definition present cs (v:LeafSummary.view) :=
    match GdsStream.at_name (cellname (LeafSummary.usage v)) cs with
    | Some _ => true
    | _ => false
    end.
  Record scan := Acc { pins:words; dictionary:PArray.array row; number:int; ok:bool }.
  Definition record_row (vs:PArray.array LeafSummary.view) used bound a r :=
    let d := item r in let dst := dest d in
    if tag r =? 0 then
      let src := hd 0 (args d) in
      Acc (PArray.set (pins a) dst src) (dictionary a) (number a)
        (ok a && (21 <=? dst) && (dst <? first) && (first <=? src) && (src <? bound) &&
         (PArray.get (pins a) dst =? dst))
    else
      let v := PArray.get vs (tag r) in
      Acc (pins a) (PArray.set (dictionary a) (name r) r) (number a+1)
        (ok a && (first <=? name r) && (name r <? bound) &&
         (tag (PArray.get (dictionary a) (name r)) =? 0) &&
         PArray.get used (tag r) && stamp v r).
  Definition build lib w cs views :=
    let n := capacity w in let rs := rows lib w in
    let init := Acc (tabulate first 0 (fun i => i)) (PArray.make n blank) 0 true in
    let vs := array_of LeafSummary.alias (LeafSummary.alias::views) in
    let used := array_of false (false :: map (present cs) views) in
    let a := fold_left (record_row vs used n) (Exact.range (count w) (PArray.get rs)) init in
    if forallb visible views && ok a && (0 <? number a) && (n <? 120000) then
      Some (Directory n (names w) (dictionary a) (pins a) (number a) used vs)
    else None.
  Fixpoint lookup fuel (ns:PArray.array text) key a b :=
    match fuel with
    | O => None
    | S k => if a <? b then
        let i := (a + b) >> 1 in let text := PArray.get ns i in
        if equal key text then Some i else if before key text then lookup k ns key a i
        else lookup k ns key (i+1) b
      else None
    end.
  Definition instance t master key :=
    match lookup 20 (labels t) key first (size t) with
    | None => None
    | Some id =>
      let r := PArray.get (cells t) id in let v := PArray.get (catalog t) (tag r) in
      if (name r <? 120000) && negb (equal (cellname (LeafSummary.usage v)) []) &&
         (0 <? tag r) && (name r =? id) && PArray.get (allowed t) (tag r) &&
         equal master (cellname (LeafSummary.usage v))
      then Some (r,v) else None
    end.
  Definition uid r i := name r * 32 + i.
  Definition capacity t := 33*(size t)+32.
  Definition connection t r v i :=
    let d := item r in let n := Cut.code (List.length (args d)) in
    if i <=? 2 then i
    else if i <=? 2+n then wire t (nth (Z.to_nat (to_Z (i-3))) (args d) 0)
         else if i =? 1 + LeafSummary.driver v then wire t (dest d)
         else size t + uid r i.
  Definition place t r v a p :=
    let i := Contact.terminal p in
    Contact.Metal (Sites.transform a (Contact.bounds p)) (Contact.low p) (Contact.high p)
                  (uid r i) (connection t r v i).
  Definition expose t r v a := map (place t r v a) (LeafSummary.geometry v).
  Lemma all_ports t r v a : visible v = true ->
    forall i, In i (ports v) -> exists p, In p (expose t r v a) /\
      Contact.owner p = uid r i /\ Contact.terminal p = connection t r v i.
  Proof.
    unfold visible. rewrite andb_true_iff. intros [_ H] i I.
    rewrite forallb_forall in H. specialize (H _ I). apply existsb_exists in H as [p [P E]].
    apply Uint63.eqb_spec in E. subst i. exists (place t r v a p).
    split; [now apply in_map|auto].
  Qed.
  Definition small r i := (name r <? 120000) && (i <? 32).
  Lemma code r i : small r i = true ->
    to_Z (uid r i) = (to_Z (name r)*32 + to_Z i)%Z.
  Proof.
    unfold small,uid. rewrite andb_true_iff,!Uint63.ltb_spec,add_spec,mul_spec.
    change (to_Z 32) with 32%Z. change (to_Z 120000) with 120000%Z.
    change wB with 9223372036854775808%Z.
    intros [A B]. pose proof (proj1 (to_Z_bounded (name r))).
    pose proof (proj1 (to_Z_bounded i)).
    rewrite (Z.mod_small (to_Z (name r) * 32)) by lia. apply Z.mod_small. lia.
  Qed.
  Theorem injective r s i j : small r i = true -> small s j = true ->
    uid r i = uid s j -> name r = name s /\ i = j.
  Proof.
    intros A B E. pose proof (code _ _ A) as U. pose proof (code _ _ B) as V.
    rewrite E in U. unfold small in *. rewrite andb_true_iff,!Uint63.ltb_spec in A,B.
    change (to_Z 32) with 32%Z in A,B.
    pose proof (proj1 (to_Z_bounded i)). pose proof (proj1 (to_Z_bounded j)).
    split; apply to_Z_inj; lia.
  Qed.
  Theorem private r i n : small r i = true -> (0 <? i) = true ->
    (n <? 120000) = true -> (to_Z n < to_Z (n + uid r i))%Z.
  Proof.
    intros A B C. rewrite Uint63.ltb_spec in B,C. change (to_Z 0) with 0%Z in B.
    rewrite add_spec, (code _ _ A). unfold small in A.
    rewrite andb_true_iff,!Uint63.ltb_spec in A. change (to_Z 32) with 32%Z in A.
    change (to_Z 120000) with 120000%Z in A,C.
    change wB with 9223372036854775808%Z.
    pose proof (proj1 (to_Z_bounded (name r))). pose proof (proj1 (to_Z_bounded n)).
    rewrite Z.mod_small by lia. lia.
  Qed.
End NetNames.
