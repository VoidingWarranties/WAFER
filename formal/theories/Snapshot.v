(* SPDX-License-Identifier: Apache-2.0 *)
(* Sparse, closed-module storage for pin-level execution. Space 1 exposes
   original byte offsets. No host callback and no uninitialized slot reads. *)
From WAFER Require Export Closed.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Peripheral.
Module Snapshot.
  Local Open Scope N_scope.
  Definition store := list (N*N*N).
  Fixpoint get (s:store) (r a:N) :=
    match s with
    | [] => None
    | (t,b,v)::s => if (t =? r) && (b =? a) then Some v else get s r a
    end.
  Definition put (s:store) (r a v:N) : store := (r,a,v)::s.
  Definition data s r a := match get s r a with Some v => v | None => 0 end.
  (* Private controller metadata. The bus only exposes regions 0..10.
     Several guest global indices may name a single store address. *)
  Definition global_key s a := match get s 11 a with Some k=>k | None=>a end.
  Definition location s (r a:N) := if r =? 5 then global_key s a else a.
  Lemma key_same s t : (forall a,get s 11 a=get t 11 a) ->
      forall a,global_key s a=global_key t a.
  Proof. unfold global_key. intros H a. now rewrite H. Qed.
  Lemma written s r a v : get (put s r a v) r a = Some v.
  Proof. unfold put. cbn [get]. now rewrite !N.eqb_refl. Qed.
  Lemma distinct s r a v t b :
    r <> t \/ a <> b -> get (put s r a v) t b = get s t b.
  Proof.
    intros H. cbn [put get]. destruct (_ && _) eqn:C; [|reflexivity].
    rewrite andb_true_iff,!N.eqb_eq in C. tauto.
  Qed.
  Definition page_info s := data s 0 1.
  Definition pages s := Words.clip 32 (page_info s).
  Definition limit s := page_info s / 2^32.
  Definition memory_ok s a n := a + N.of_nat n <=? pages s * 65536.
  Fixpoint gather s a (n:nat) :=
    match n with O => 0 | S n => data s 4 a + 256 * gather s (a+1) n end.
  Fixpoint scatter s a (n:nat) v :=
    match n with
    | O => s
    | S n => scatter (put s 4 a (v mod 256)) (a+1) n (v / 256)
    end.
  Definition code_at (code:list N) a n :=
    if a + N.of_nat n <=? N.of_nat (length code)
    then Some (Transactions.unpack (firstn n (skipn (N.to_nat a) code))) else None.
  Definition fetch code s (q:command) :=
    let a := address q in let n:=size q in let r:=region q in
    match r with
    | 1 => code_at code a n
    | 4 => if memory_ok s a n then Some (gather s a n) else None
    | 7 => if Nat.eqb n 4 then get s r a else None
    | _ => if Nat.eqb n 8 then get s r (location s r a) else None
    end.
  Definition change (mutable:list N) s (q:command) v :=
    let a := address q in let n:=size q in let r:=region q in
    match r with
    | 0 => if (a =? 1) && Nat.eqb n 4 && (pages s <=? v) && (v <=? limit s) && (v <=? 65536)
           then Some (put s 0 1 (limit s*2^32 + v)) else None
    | 2 | 3 => if Nat.eqb n 8 && (a <? if r =? 2 then 65535 else 32767)
               then Some (put s r a v) else None
    | 4 => if memory_ok s a n then Some (scatter s a n v) else None
    | 5 => if Nat.eqb n 8 && existsb (N.eqb a) mutable then Some (put s r (global_key s a) v) else None
    | _ => None
    end.
  Definition closed code mutable := Port store
    (fun s q => option_map (fun v=>(s,v)) (fetch code s q)) (change mutable).
  Theorem immutable code mutable s q s' v :
    region q = 1 -> Peripheral.write (closed code mutable) s q v <> Some s'.
  Proof. intro R. cbn [closed Peripheral.write change]. unfold change. rewrite R. discriminate. Qed.
  Lemma untouched r b s a n v :
    r <> 4 \/ b < a \/ a + N.of_nat n <= b ->
    get (scatter s a n v) r b = get s r b.
  Proof.
    revert a s v. induction n; intros a s v H; [reflexivity|].
    rewrite Nat2N.inj_succ in H. cbn [scatter]. rewrite IHn by lia. apply distinct. lia.
  Qed.
  Theorem little_endian s a n v :
    v < 256^N.of_nat n -> gather (scatter s a n v) a n = v.
  Proof.
    revert a s v. induction n; intros a s v L.
    - cbn in *. lia.
    - rewrite Nat2N.inj_succ,N.pow_succ_r' in L.
      cbn [scatter gather]. rewrite IHn by (apply N.Div0.div_lt_upper_bound;exact L).
      unfold data. rewrite untouched by lia. rewrite written. rewrite N.add_comm.
      symmetry. apply N.div_mod. discriminate.
  Qed.
  Lemma zero_memory s :
    (forall a, 65536 * pages s <= a -> get s 4 a = None) ->
    forall n a, 65536 * pages s <= a -> gather s a n = 0.
  Proof.
    intros H n. induction n as [|n IH]; intros a B; [reflexivity|].
    cbn [gather]. rewrite IH by lia. unfold data. now rewrite H.
  Qed.
  Theorem growth s t v :
    change [] s (Command 0 1 4 false) v = Some t ->
    pages t = v /\ pages s <= v /\ v <= limit s /\ limit t = limit s /\
    (forall r a, r <> 0 \/ a <> 1 -> get t r a = get s r a).
  Proof.
    unfold change. cbn [address region size]. destruct (_ && _) eqn:E; [|discriminate].
    injection 1 as <-. rewrite !andb_true_iff,!N.leb_le in E.
    destruct E as [[[_ A] B] L].
    assert (P:page_info (put s 0 1 (limit s*2^32+v)) = limit s*2^32+v).
    { unfold page_info,data. now rewrite written. }
    split.
    - change (Words.clip 32 (page_info (put s 0 1 (limit s*2^32+v))) = v). rewrite P. unfold Words.clip. change (Words.modulus 32) with (2^32).
      symmetry. apply N.mod_unique with (limit s); [lia|ring].
    - split; [exact A|]. split; [exact B|]. split.
      + change (page_info (put s 0 1 (limit s*2^32+v)) / 2^32 = limit s). rewrite P. symmetry. apply N.div_unique with v; [lia|ring].
      + intros r a H. apply distinct. lia.
  Qed.
End Snapshot.
