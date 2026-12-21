(* SPDX-License-Identifier: Apache-2.0 *)
(* Extensional refinement of the memory region, including all invisible
   bytes past the current size. Unallocated storage reads as zero here. *)
From WAFER Require Export Snapshot ModelReview ModelExamples.
From Wasm Require Export list_extra memory_list datatypes operations.
From Coq Require Import List Bool NArith ZArith Lia.
Import ListNotations.
Module Linear.
  Local Open Scope N_scope.
  Definition limit (m:memory) := match mem_max_opt m with Some n => n | _ => 65536 end.
  Definition octet (b:Integers.byte) := Z.to_N (Byte.unsigned b).
  Definition peek (d:memory_list) i :=
    match mem_lookup i d with Some b => octet b | _ => 0 end.
  Record image (s:Snapshot.store) (d:memory_list) : Prop := {
    origin: ml_init d = Byte.repr 0;
    capacity: memory_list.mem_length d = Snapshot.pages s * 65536;
    agrees: forall i, peek d i = Snapshot.data s 4 i
  }.
  Record represents (s:Snapshot.store) (m:memory) : Prop := {
    valid: image s (mem_data m);
    maximum: limit m = Snapshot.limit s;
    capped: Snapshot.pages s <= 65536;
    allowed: Snapshot.pages s <= Snapshot.limit s
  }.
  Lemma length s m : represents s m ->
    mem_length m = Snapshot.pages s * 65536.
  Proof. intros [I]. exact (capacity _ _ I). Qed.
  Lemma size s m : represents s m -> mem_size m = Snapshot.pages s.
  Proof. intro I. unfold mem_size. rewrite (length _ _ I). apply N.div_mul. discriminate. Qed.
  Lemma positive b : (0 <= Byte.unsigned b < 256)%Z.
  Proof. exact (Byte.unsigned_range b). Qed.
  Lemma small b : octet b < 256.
  Proof. pose proof (positive b). unfold octet. lia. Qed.
  Lemma from_byte b : Z.of_N (octet b) = Byte.unsigned b.
  Proof. pose proof (positive b). unfold octet. lia. Qed.
  Lemma lookup s d i :
    image s d -> i < Snapshot.pages s * 65536 ->
    exists b, mem_lookup i d = Some b /\ octet b = Snapshot.data s 4 i.
  Proof.
    intros I L. pose proof (agrees _ _ I i) as E.
    unfold peek in E. destruct (mem_lookup i d) as [b|] eqn:M; [now exists b|].
    unfold mem_lookup in M. apply nth_error_None in M.
    rewrite <- (capacity _ _ I) in L. unfold memory_list.mem_length in L. lia.
  Qed.
  Definition offsets d a k n :=
    those0 (map (fun j => mem_lookup (a+N.of_nat j) d) (seq.iota k n)).
  Lemma gather s d a k n :
    image s d ->
    a + N.of_nat k + N.of_nat n <= Snapshot.pages s * 65536 ->
    exists bs, offsets d a k n = Some bs /\ Datatypes.length bs = n /\
      Memdata.decode_int bs = Z.of_N (Snapshot.gather s (a + N.of_nat k) n).
  Proof.
    intro I. revert k. induction n as [|n IH]; intros k L; [now exists []|].
    destruct (lookup _ _ (a+N.of_nat k) I ltac:(lia)) as [b [F V]].
    destruct (IH (S k) ltac:(lia)) as [bs [O [H T]]].
    exists (b::bs). split.
    - unfold offsets in *. cbn [seq.iota map]. now rewrite F; cbn [those0];rewrite O.
    - split; [now simpl;rewrite H|].
      change (Byte.unsigned b + Memdata.decode_int bs * 256 =
               Z.of_N (Snapshot.data s 4 (a+N.of_nat k) +
                       256*Snapshot.gather s (a+N.of_nat k+1) n))%Z.
      replace (a + N.of_nat (S k)) with (a+N.of_nat k+1) in T by lia.
      rewrite <-V,<-from_byte, N2Z.inj_add,N2Z.inj_mul,T. ring.
  Qed.

  Theorem load_ok s m a off n :
    represents s m -> a+off+N.of_nat n <= Snapshot.pages s * 65536 ->
    exists bs, load m a off n = Some bs /\ Datatypes.length bs = n /\
      Memdata.decode_int bs = Z.of_N (Snapshot.gather s (a+off) n).
  Proof.
    intros I L. unfold load. rewrite (length _ _ I),N.add_assoc, (proj2 (N.leb_le _ _) L).
    destruct (gather s (mem_data m) (a+off) O n (valid _ _ I) ltac:(lia))
      as [bs [G [H D]]]. exists bs. rewrite N.add_0_r in D.
    split; [unfold read_bytes;rewrite <- those_those0;exact G|auto].
  Qed.
  Theorem load_bad s m a off n :
    represents s m -> Snapshot.pages s * 65536 < a+off+N.of_nat n ->
    load m a off n = None.
  Proof.
    intros I L. unfold load. rewrite (length _ _ I),N.add_assoc,(proj2 (N.leb_gt _ _) L).
    reflexivity.
  Qed.
  Lemma put_pages s a b :
    Snapshot.pages (Snapshot.put s 4 a b) = Snapshot.pages s /\
    Snapshot.limit (Snapshot.put s 4 a b) = Snapshot.limit s.
  Proof.
    unfold Snapshot.pages,Snapshot.limit,Snapshot.page_info,Snapshot.data.
    rewrite Snapshot.distinct by (left;discriminate). auto.
  Qed.
  Lemma update s d a b :
    image s d -> a < Snapshot.pages s * 65536 ->
    exists d', mem_update a b d = Some d' /\
      image (Snapshot.put s 4 a (octet b)) d'.
  Proof.
    intros I L. rewrite <- (capacity _ _ I) in L.
    assert (E: exists d', Some d' = mem_update a b d).
    { unfold mem_update. unfold memory_list.mem_length in L.
      rewrite (proj2 (N.ltb_lt _ _) L). eexists. reflexivity. }
    destruct E as [d' E]. exists d'. split; [symmetry;assumption|].
    constructor.
    - pose proof E as F. unfold mem_update in F. destruct (_ <? _) in F; [|discriminate].
      injection F as ->. exact (origin _ _ I).
    - rewrite (memory_list_ax_length_constant_update a b d d' E),
        (proj1 (put_pages _ _ _)). exact (capacity _ _ I).
    - intro i. unfold peek. destruct (N.eq_dec i a) as [->|K].
      + rewrite (memory_list_ax_lookup_update d d' a b L E).
        unfold Snapshot.data. now rewrite Snapshot.written.
      + rewrite (memory_list_ax_lookup_skip d d' i a b K E).
        unfold Snapshot.data. rewrite Snapshot.distinct by lia. exact (agrees _ _ I i).
  Qed.

  Lemma write_byte v : octet (Byte.repr (Z.of_N v)) = v mod 256.
  Proof.
    apply N2Z.inj. now rewrite from_byte,Byte.unsigned_repr_eq,N2Z.inj_mod.
  Qed.
  Definition write_step (a:N) : nat*option memory_list -> Integers.byte -> nat*option memory_list :=
    fun '(i,d) b =>
    ((i+1)%nat,match d with
               | Some x => mem_update (a+N.of_nat i) b x
               | _ => None
               end).
  Definition encoded n v := Memdata.encode_int n (Z.of_N v).
  Lemma cons_encoded n v :
    encoded (S n) v = Byte.repr (Z.of_N v) :: encoded n (v/256).
  Proof. unfold encoded. rewrite N2Z.inj_div. reflexivity. Qed.
  Lemma scatter a n k s d v :
    image s d -> a+N.of_nat k+N.of_nat n <= Snapshot.pages s * 65536 ->
    exists d', fold_left (write_step a) (encoded n v) (k,Some d) =
                 ((k+n)%nat,Some d') /\
      image (Snapshot.scatter s (a+N.of_nat k) n v) d'.
  Proof.
    revert s d v k. induction n as [|n IH]; intros s d v k I L.
    - exists d. rewrite Nat.add_0_r. auto.
    - rewrite cons_encoded. cbn [fold_left Snapshot.scatter].
      pose proof (update s d (a+N.of_nat k) (Byte.repr (Z.of_N v)) I ltac:(lia)) as [d' [U K]].
      rewrite write_byte in K. unfold write_step at 2. rewrite U.
      destruct (IH _ _ (v/256) (k+1)%nat K ltac:(rewrite (proj1 (put_pages _ _ _));lia))
        as [d'' [E G]]. exists d''. split.
      + rewrite E. replace (k+1+n)%nat with (k+S n)%nat by lia. reflexivity.
      + now replace (a+N.of_nat k+1) with (a+N.of_nat (k+1)) by lia.
  Qed.

  Definition unsigned (v:value) :=
    match v with
    | VAL_int32 i => Wasm_int.Int32.unsigned i
    | VAL_int64 i => Wasm_int.Int64.unsigned i
    | VAL_float32 f => Int.unsigned (Float32.to_bits f)
    | VAL_float64 f => Int64.unsigned (Float.to_bits f)
    end.
  Definition raw v := Z.to_N (unsigned v).
  Lemma bits_ok v : operations.bits v = encoded (t_length (typeof v)) (raw v).
  Proof.
    unfold encoded,raw. rewrite Z2N.id.
    - destruct v; reflexivity.
    - destruct v as [x|x|x|x]; cbn [unsigned].
      + apply Wasm_int.Int32.unsigned_range.
      + apply Wasm_int.Int64.unsigned_range.
      + apply Int.unsigned_range.
      + apply Int64.unsigned_range.
  Qed.
  Lemma truncate n m v :
    (n <= m)%nat -> bytes_takefill (Byte.repr 0) n (encoded m v) = encoded n v.
  Proof.
    revert m v. induction n as [|n IH]; intros [|m] v H; try lia; try reflexivity.
    rewrite !cons_encoded. cbn [bytes_takefill]. f_equal. apply IH. lia.
  Qed.
  Lemma scatter_pages s a n v :
    Snapshot.pages (Snapshot.scatter s a n v) = Snapshot.pages s /\
    Snapshot.limit (Snapshot.scatter s a n v) = Snapshot.limit s.
  Proof.
    unfold Snapshot.pages,Snapshot.limit,Snapshot.page_info,Snapshot.data.
    rewrite Snapshot.untouched by (left;discriminate). auto.
  Qed.
  Theorem store_ok s m a off n v :
    represents s m -> a+off+N.of_nat n <= Snapshot.pages s * 65536 ->
    (n <= t_length (typeof v))%nat ->
    exists m', store m a off (operations.bits v) n = Some m' /\
      represents (Snapshot.scatter s (a+off) n (raw v)) m'.
  Proof.
    intros I L V. unfold store. rewrite (length _ _ I),(proj2 (N.leb_le _ _) L).
    rewrite bits_ok,(truncate _ _ _ V).
    destruct (scatter (a+off) n O s _ (raw v) (valid _ _ I) ltac:(lia)) as [d [F K]].
    change (N.of_nat O) with 0 in K. rewrite N.add_0_r in K.
    exists (Build_memory d (mem_max_opt m)). split.
    - change (match (let '(_,x) := fold_left (write_step (a+off)) (encoded n (raw v)) (O,Some (mem_data m)) in x)
                 with
                 | Some y => Some (Build_memory y (mem_max_opt m))
                 | None => None
                 end = Some (Build_memory d (mem_max_opt m))).
      now rewrite F.
    - destruct (scatter_pages s (a+off) n (raw v)) as [P M].
      constructor; [exact K|rewrite M;exact (maximum _ _ I)|rewrite P;exact (capped _ _ I)|
        rewrite P,M;exact (allowed _ _ I)].
  Qed.
  Theorem store_bad s m a off n v :
    represents s m -> Snapshot.pages s * 65536 < a+off+N.of_nat n ->
    store m a off (operations.bits v) n = None.
  Proof. intros I L. unfold store. now rewrite (length _ _ I),(proj2 (N.leb_gt _ _) L). Qed.

  Definition grown (m:memory) delta :=
    Build_memory (memory_list.mem_grow (delta*page_size) (mem_data m)) (mem_max_opt m).
  Lemma grow_choice s m delta :
    represents s m ->
    mem_grow m delta =
    let sum:=Snapshot.pages s+delta in
    if (sum <=? 65536) && (sum <=? Snapshot.limit s)
      then Some (grown m delta) else None.
  Proof.
    intro I. unfold mem_grow. rewrite (size _ _ I), <-(maximum _ _ I).
    unfold limit,page_limit. destruct (_ <=? 65536) eqn:E; [|reflexivity].
    destruct (mem_max_opt m) eqn:L.
    - unfold grown. rewrite L. reflexivity.
    - unfold grown. rewrite E,L. reflexivity.
  Qed.
  Lemma extend_preserves d n i :
    ml_init d = Byte.repr 0 ->
    peek (memory_list.mem_grow n d) i = peek d i.
  Proof.
    intro Z. unfold peek,mem_lookup. cbn [ml_data memory_list.mem_grow]. rewrite Z.
    destruct (lt_dec (N.to_nat i) (Datatypes.length (ml_data d))) as [L|L].
    - now rewrite nth_error_app1 by lia.
    - rewrite nth_error_app2 by lia.
      rewrite (proj2 (nth_error_None (ml_data d) (N.to_nat i)) ((proj1 (Nat.nlt_ge _ _)) L)).
      destruct (lt_dec (N.to_nat i - Datatypes.length (ml_data d)) (N.to_nat n)).
      + now rewrite nth_error_repeat by lia.
      + match goal with |- context[nth_error ?xs ?k] =>
          rewrite (proj2 (nth_error_None xs k) ltac:(rewrite repeat_length;lia)) end. reflexivity.
  Qed.

  Definition growth := Peripheral.Command 0 1 4 false.
  Theorem grows s m delta :
    represents s m -> let n := Snapshot.pages s + delta in
    n <= 65536 -> n <= Snapshot.limit s ->
    exists s' m', mem_grow m delta = Some m' /\
      Snapshot.change [] s growth n = Some s' /\
      represents s' m' /\ Snapshot.pages s' = n /\
      (forall i, Snapshot.data s' 4 i = Snapshot.data s 4 i) /\
      (forall i, Snapshot.pages s*65536 <= i -> Snapshot.data s' 4 i = 0).
  Proof.
    intros I n B M.
    set (s' := Snapshot.put s 0 1 (Snapshot.limit s*2^32+n)).
    assert (C: Snapshot.change [] s growth n = Some s').
    { change ((if (Snapshot.pages s <=? n) && (n <=? Snapshot.limit s) && (n <=? 65536)
             then Some s' else None) = Some s').
      rewrite (proj2 (N.leb_le _ _) M),(proj2 (N.leb_le _ _) B),
        (proj2 (N.leb_le _ _) (ltac:(unfold n;lia) : Snapshot.pages s <= n)). reflexivity. }
    destruct (Snapshot.growth s s' n C) as [P [_ [_ [L U]]]].
    assert (D:forall i, Snapshot.data s' 4 i = Snapshot.data s 4 i).
    { intro i. unfold Snapshot.data. now rewrite U by (left;discriminate). }
    exists s',(grown m delta). split.
    - rewrite (grow_choice _ _ _ I). cbv zeta. fold n.
      now rewrite (proj2 (N.leb_le _ _) M),(proj2 (N.leb_le _ _) B).
    - split;[exact C|]. pose proof (valid _ _ I) as V. split.
      + constructor.
        * constructor.
          -- exact (origin _ _ V).
          -- rewrite P. pose proof (capacity _ _ V) as K.
             unfold memory_list.mem_length in *. cbn [grown memory_list.mem_grow mem_data ml_data].
             rewrite app_length,repeat_length,Nat2N.inj_add,N2Nat.id,K.
             change page_size with 65536. unfold n. ring.
          -- intro i. rewrite D,<-(agrees _ _ V i). apply extend_preserves. exact (origin _ _ V).
        * rewrite L. exact (maximum _ _ I).
        * now rewrite P.
        * now rewrite P,L.
      + split; [exact P|]. split;[exact D|]. intros i H. rewrite D,<-(agrees _ _ V).
        unfold peek. rewrite (memory_list_ax_lookup_out_of_bounds _ i).
        * reflexivity.
        * rewrite (capacity _ _ V). lia.
  Qed.
  Theorem grows_failed s m delta :
    represents s m -> let n := Snapshot.pages s+delta in
    (65536 < n \/ Snapshot.limit s < n) ->
    mem_grow m delta = None.
  Proof.
    intros I n H. rewrite (grow_choice _ _ _ I). cbv zeta. fold n.
    destruct (_ && _) eqn:E; [|reflexivity]. rewrite andb_true_iff,!N.leb_le in E. lia.
  Qed.
End Linear.
