(* SPDX-License-Identifier: Apache-2.0 *)
(* Pair the exact word evaluator with a persistent-array interpretation.
   Shift and mask implement division and reduction modulo powers of two.
   The source of every assignment remains the pre-edge register file. *)
From WAFER Require Export BankArray.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Words Mirror.
Module Quick.
  Local Open Scope N_scope.
  Local Notation grid:=BankArray.table.
  Definition lowbits n:=
    let mask:=N.ones (N.of_nat n) in fun v=>N.land v mask.
  Definition slice n k:=
    let first:=N.of_nat n in let mask:=N.ones (N.of_nat k) in
    fun v=>N.land (N.shiftr v first) mask.
  Lemma mask n v:lowbits n v=clip n v.
  Proof. apply N.land_ones. Qed.
  Lemma shift n k v:slice n k v=field n k v.
  Proof. unfold slice. now rewrite N.shiftr_div_pow2,N.land_ones. Qed.
  Record signal n := Wire {
    src:Mirror.signal n;
    op:grid->pins->N;
    exact:forall m p,op m p=compute src (BankArray.view m) p
  }.
  Arguments Wire {_} _ _ _.
  Arguments src {_} _.
  Arguments op {_} _.
  Arguments exact {_} _ _ _.
  Definition bit:=signal 1.
  Definition rd r:=Wire (Mirror.rd r) (fun m _=>BankArray.read m r)
    (fun m _=>BankArray.link m r).
  Definition pin i:=Wire (Mirror.pin i) (fun _ p=>p i) (fun _ _=>eq_refl).
  Definition lit n v:=
    let c:=clip n v in Wire (Mirror.lit n v) (fun _ _=>c) (fun _ _=>eq_refl).
  Definition low:=lit 1 0.
  Definition high:=lit 1 1.
  Definition mux {n} (c:bit) (a b:signal n):signal n.
  Proof.
    refine (Wire (Mirror.mux (src c) (src a) (src b))
      (fun m p=>if truth (op c m p) then op a m p else op b m p) _).
    intros. cbv beta zeta. rewrite !exact. reflexivity.
  Defined.
  Definition inv {n} (a:signal n):signal n.
  Proof.
    refine (Wire (Mirror.inv (src a))
      (let v:=white n in fun m p=>v-op a m p) _).
    intros. cbv beta zeta. rewrite exact. reflexivity.
  Defined.
  Definition cut {n} (k j:nat) (a:signal n):signal j.
  Proof.
    refine (Wire (Mirror.cut k j (src a))
      (let f:=slice k j in fun m p=>f (op a m p)) _).
    intros. cbv beta zeta. rewrite shift,exact. reflexivity.
  Defined.
  Definition binary {i j n} (f:Mirror.signal i->Mirror.signal j->Mirror.signal n)
      (g:N->N->N) (a:signal i) (b:signal j)
      (pr:forall m p,g (compute (src a) m p) (compute (src b) m p)=compute (f (src a) (src b)) m p):signal n.
  Proof.
    refine (Wire (f (src a) (src b)) (fun m p=>g (op a m p) (op b m p)) _).
    intros. cbv beta zeta. rewrite !exact. apply pr.
  Defined.
  Definition band {n} (a b:signal n):=binary Mirror.band N.land a b (fun _ _=>eq_refl).
  Definition bor {n} (a b:signal n):=binary Mirror.bor N.lor a b (fun _ _=>eq_refl).
  Definition bxor {n} (a b:signal n):=binary Mirror.bxor N.lxor a b (fun _ _=>eq_refl).
  Definition plus {n} (a b:signal n):=binary Mirror.plus
    (let f:=lowbits n in fun x y=>f (x+y)) a b (fun _ _=>mask _ _).
  Definition minus {n} (a b:signal n):=binary Mirror.minus
    (let f:=lowbits n in let z:=modulus n in fun x y=>f (z+x-y)) a b (fun _ _=>mask _ _).
  Definition eqs {n} (a b:signal n):=binary Mirror.eqs
    (fun x y=>flag (x=?y)) a b (fun _ _=>eq_refl).
  Definition nes {n} (a b:signal n):=binary Mirror.nes
    (fun x y=>flag (negb (x=?y))) a b (fun _ _=>eq_refl).
  Definition cmp {n} sg c (a b:signal n):=binary (Mirror.cmp sg c)
    (fun x y=>flag (Words.compare n sg c x y)) a b (fun _ _=>eq_refl).
  Definition cat {n m} (a:signal n) (b:signal m):signal (m+n).
  Proof.
    refine (binary Mirror.cat
      (let k:=N.of_nat m in fun x y=>N.shiftl x k + y) a b _).
    intros. cbv beta zeta. rewrite N.shiftl_mul_pow2. reflexivity.
  Defined.
  Record patch:=Edit {
    slow:Mirror.patch;
    apply_to:grid->pins->grid->grid;
    correct:forall s p d,BankArray.shape d ->
      BankArray.shape (apply_to s p d) /\
      forall r,BankArray.get (apply_to s p d) r=
        run slow (BankArray.view s) p r (BankArray.get d r)
  }.
  Definition skip:=Edit Mirror.skip (fun _ _ d=>d)
    (fun _ _ _ H=>conj H (fun _=>eq_refl)).
  Definition reset:=Edit Mirror.reset (fun _ _ _=>BankArray.blank)
    (fun _ _ _ _=>conj BankArray.size (fun _=>PArray.get_make _ _ _ _)).
  Definition put r (v:signal (width r)):patch.
  Proof.
    refine (Edit (Mirror.put r (src v)) (fun s p d=>BankArray.put d r (op v s p)) _).
    intros s p d H. split;[apply BankArray.room;exact H|].
    intro i. rewrite BankArray.update by exact H. rewrite exact. reflexivity.
  Defined.
  Definition both (a b:patch):patch.
  Proof.
    refine (Edit (Mirror.both (slow a) (slow b))
      (fun s p d=>apply_to b s p (apply_to a s p d)) _).
    intros s p d H. destruct (correct a s p d H) as [A V].
    destruct (correct b s p _ A) as [B W]. split;[exact B|].
    intro i. rewrite W,V. reflexivity.
  Defined.
  Definition either (c:bit) (a b:patch):patch.
  Proof.
    refine (Edit (Mirror.either (src c) (slow a) (slow b))
      (fun s p d=>if truth (op c s p) then apply_to a s p d else apply_to b s p d) _).
    intros s p d H. rewrite exact. cbn [Mirror.either run].
    destruct (truth (compute _ _ _));apply correct;exact H.
  Defined.
End Quick.
