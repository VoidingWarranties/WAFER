(* SPDX-License-Identifier: Apache-2.0 *)
(* Canonical serialization into the processor's numbered regions.
   Omit zero bytes in linear memory. A subsequent grow sees zeros. *)
From Sable Require Export TypeKeys.
From Wasm Require Import datatypes operations.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module Rows.
  Local Open Scope N_scope.
  Import Snapshot.
  Module D:=Declarations.
  Fixpoint vector r a xs (tail:store) :=
    match xs with []=>tail|x::ys=>put (vector r (a+1) ys tail) r a x end.
  Fixpoint labels (xs:list Blocks.entry) (tail:store) :=
    match xs with []=>tail|(x,d,e)::ys=>put (labels ys tail) 9 x (Records.pair d e) end.
  Fixpoint sparse a xs : store :=
    match xs with
    | []=>[]
    | x::ys=>let tail:=sparse (a+1) ys in if x=?0 then tail else put tail 4 a x end.
  Lemma skip r a xs tail t j : r<>t ->
    get (vector r a xs tail) t j=get tail t j.
  Proof.
    intro H. revert a. induction xs as [|x xs IH];intro a;[reflexivity|].
    cbn [vector]. rewrite distinct by auto. apply IH.
  Qed.
  Lemma cell r a xs tail j :
    forall x,nth_error xs j=Some x -> get (vector r a xs tail) r (a+N.of_nat j)=Some x.
  Proof.
    revert a j. induction xs as [|y xs IH];intros a [|j] x E;try discriminate.
    - inversion E;subst. rewrite N.add_0_r. apply written.
    - cbn [vector]. rewrite distinct by (right;lia).
      replace (a+N.of_nat (S j)) with (a+1+N.of_nat j) by lia. apply IH;exact E.
  Qed.
  Lemma slot r xs tail j x : nth_error xs j=Some x ->
    get (vector r 0 xs tail) r (N.of_nat j)=Some x.
  Proof. exact (cell r 0 xs tail j x). Qed.
  Lemma outside a xs j : j<a -> get (sparse a xs) 4 j=None.
  Proof.
    revert a. induction xs as [|x xs IH];intros a H;[reflexivity|].
    cbn [sparse]. destruct (x=?0); [|rewrite distinct by (right;lia)]; apply IH;lia.
  Qed.
  Lemma read a xs j :
    data (sparse a xs) 4 (a+N.of_nat j)=nth j xs 0.
  Proof.
    revert a j. induction xs as [|x xs IH];intros a [|j];try reflexivity.
    - cbn [sparse]. rewrite N.add_0_r. unfold data.
      destruct (N.eqb_spec x 0) as [->|H].
      + rewrite outside by lia. reflexivity.
      + rewrite written;reflexivity.
    - cbn [sparse nth]. replace (a+N.of_nat (S j)) with (a+1+N.of_nat j) by lia.
      destruct (x=?0);[apply IH|]. unfold data. rewrite distinct by (right;lia). apply IH.
  Qed.
  Lemma other xs tail t j : 9<>t -> get (labels xs tail) t j=get tail t j.
  Proof.
    intro U. induction xs as [|[[a d] e] xs IH]; [reflexivity|].
    cbn [labels]. now rewrite distinct by auto.
  Qed.
  Lemma locate xs tail row :
    NoDup (map Blocks.key xs) -> In row xs -> Blocks.mapped (labels xs tail) row.
  Proof.
    induction xs as [|[[a d] e] xs IH];[intros _ []|]. intros U [E|E].
    - subst. apply written.
    - apply NoDup_cons_iff in U as [V W]. destruct row as [[b f] g].
      cbn [Blocks.mapped labels]. rewrite distinct;[exact (IH W E)|].
      right. intro K. apply V. subst a. exact (in_map Blocks.key xs (b,f,g) E).
  Qed.

  Record bundle := Bundle {
    index:N; count:N; current:N; maximum:N;
    arguments:list value;
    globals:list N;
    aliases:list N;
    descriptors:list N;
    signatures:list N;
    table:list N;
    blocks:list Blocks.entry;
    bytes:list N
  }.
  Definition pack b :=
    put (put
      (vector 2 0 (map Linear.raw (arguments b))
      (vector 5 0 (globals b)
      (vector 11 0 (aliases b)
      (vector 6 0 (descriptors b)
      (vector 7 0 (signatures b)
      (vector 8 0 (table b)
      (labels (blocks b) (sparse 0 (bytes b)))))))))
      0 1 (Records.pair (current b) (maximum b)))
      0 0 (Records.pair (index b) (count b)).
  Lemma begin_at b : index b<2^32 -> count b<2^32 ->
    current b<=maximum b -> maximum b<=65536 ->
    Launch.header (pack b) (index b) (count b) (current b) (maximum b).
  Proof.
    intros A B C D0. constructor;[exact A|exact B|apply written|].
    split;[exact C|]. split;[exact D0|]. reflexivity.
  Qed.
  Lemma input b : NativeCall.arguments (pack b) 0 (arguments b).
  Proof.
    intros j v E. unfold pack. rewrite !distinct by (left;discriminate).
    apply slot. now rewrite nth_error_map,E.
  Qed.
  Ltac at_slot :=
    intros E;unfold pack;rewrite !distinct by (left;discriminate);
    repeat rewrite skip by discriminate; now apply slot.
  Lemma glob b j x : nth_error (globals b) j=Some x ->
    get (pack b) 5 (N.of_nat j)=Some x.
  Proof. at_slot. Qed.
  Lemma alias b j x : nth_error (aliases b) j=Some x ->
    get (pack b) 11 (N.of_nat j)=Some x.
  Proof. at_slot. Qed.
  Lemma unaliased b j : aliases b=[] -> global_key (pack b) j=j.
  Proof.
    intro H. unfold global_key,pack. rewrite !distinct by (left;discriminate).
    rewrite H. cbn [vector]. repeat rewrite skip by discriminate.
    rewrite other by discriminate.
    enough (K:forall a xs,get (sparse a xs) 11 j=None) by now rewrite K.
    intros a xs. revert a. induction xs as [|x xs IH];intro a;[reflexivity|].
    cbn [sparse]. destruct (x=?0);[apply IH|]. rewrite distinct by (left;discriminate).
    apply IH.
  Qed.
  (* The first occurrence of each store address owns the word.
     Elide the vector on a fresh, closed instance. *)
  Definition keys (js:list nat) :=
    if list_eq_dec Nat.eq_dec js (List.seq O (length js)) then []
    else map (TypeKeys.rank Nat.eq_dec js) js.
  Lemma direct n:keys (List.seq O n)=[].
  Proof.
    unfold keys. rewrite seq_length. destruct (list_eq_dec _ _ _);congruence.
  Qed.
  Lemma first b js j k : aliases b=keys js ->
    nth_error js j=Some k ->
    Variables.key (pack b) j=TypeKeys.rank Nat.eq_dec js k.
  Proof.
    unfold keys,Variables.key. destruct (list_eq_dec _ _ _) as [X|X];intros H J.
    - rewrite unaliased by exact H.
      assert (U:NoDup js) by (rewrite X;apply seq_NoDup).
      pose proof (TypeKeys.hit Nat.eq_dec js k (nth_error_In _ _ J)) as P.
      assert (Y:j=N.to_nat (TypeKeys.rank Nat.eq_dec js k)).
      { apply (proj1 (NoDup_nth_error _) U);[apply nth_error_Some|];congruence. }
      lia.
    - unfold global_key. rewrite (alias b j (TypeKeys.rank Nat.eq_dec js k));[reflexivity|].
      now rewrite H,nth_error_map,J.
  Qed.
  Theorem route b i : aliases b=keys (inst_globs i) ->
    Variables.routing (pack b) i.
  Proof.
    intros H l r x y X Y. rewrite (first _ _ _ _ H X),(first _ _ _ _ H Y).
    split;[|now intros ->].
    pose proof (TypeKeys.hit Nat.eq_dec _ _ (nth_error_In _ _ X)).
    pose proof (TypeKeys.hit Nat.eq_dec _ _ (nth_error_In _ _ Y)). congruence.
  Qed.
  Lemma descriptor b j x : nth_error (descriptors b) j=Some x ->
    get (pack b) 6 (N.of_nat j)=Some x.
  Proof. at_slot. Qed.
  Lemma signature b j x : nth_error (signatures b) j=Some x ->
    get (pack b) 7 (N.of_nat j)=Some x.
  Proof. at_slot. Qed.
  Lemma element b j x : nth_error (table b) j=Some x ->
    get (pack b) 8 (N.of_nat j)=Some x.
  Proof. at_slot. Qed.
  Lemma mapped b : NoDup (map Blocks.key (blocks b)) ->
    Forall (Blocks.mapped (pack b)) (blocks b).
  Proof.
    intro U. apply Forall_forall. intros [[a d] e] E.
    cbn [Blocks.mapped]. unfold pack. rewrite !distinct by (left;discriminate).
    repeat rewrite skip by discriminate. exact (locate _ _ (a,d,e) U E).
  Qed.
  Lemma byte b a : data (pack b) 4 a=nth (N.to_nat a) (bytes b) 0.
  Proof.
    unfold pack,data. rewrite !distinct by (left;discriminate).
    repeat rewrite skip by discriminate. rewrite other by discriminate.
    rewrite <- (read 0),N2Nat.id. reflexivity.
  Qed.
  Definition heap m :=
    ml_init (mem_data m)=Byte.repr 0 /\
    memory_list.mem_length (mem_data m)=mem_size m*65536 /\
    mem_size m<=Linear.limit m<=65536.
  Lemma memory b m : heap m ->
    bytes b=map Linear.octet (ml_data (mem_data m)) ->
    current b=mem_size m -> maximum b=Linear.limit m ->
    Linear.represents (pack b) m.
  Proof.
    intros [O [S [L H]]] D0 P Q.
    assert (U:page_info (pack b)=Records.pair (mem_size m) (Linear.limit m)).
    { unfold page_info,data,pack. rewrite distinct by (right;discriminate).
      now rewrite written,P,Q. }
    assert (X:pages (pack b)=mem_size m).
    { unfold pages,Words.clip,Words.modulus. rewrite U. unfold Records.pair.
      symmetry. apply N.mod_unique with (Linear.limit m);lia. }
    assert (Y:limit (pack b)=Linear.limit m).
    { unfold limit. rewrite U. unfold Records.pair. symmetry. apply N.div_unique with (mem_size m);lia. }
    constructor;[|congruence|lia|lia]. constructor;[exact O|congruence|].
    intro j. rewrite byte,D0. unfold Linear.peek,memory_list.mem_lookup.
    destruct (nth_error (ml_data (mem_data m)) (N.to_nat j)) as [x|] eqn:T.
    - symmetry. apply nth_error_nth. rewrite nth_error_map. exact (f_equal (option_map Linear.octet) T).
    - apply nth_error_None in T. symmetry. apply nth_overflow. now rewrite map_length.
  Qed.
End Rows.
