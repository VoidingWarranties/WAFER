(* SPDX-License-Identifier: Apache-2.0 *)
(* Each construction has an executable word interpretation and the exact
   Kôika term it implements. The equations below quantify over every bank
   and pin value, including intermediate states unreachable after reset. *)
From WAFER Require Export Words.
From Coq Require Import NArith ZArith Lia List Bool.
Import ListNotations Processor Words.
Module Mirror.
  Local Open Scope N_scope.
  Definition file := reg -> N.
  Definition pins := input -> N.
  Definition lookup (xs:list N) : file := fun r => nth (finite_index r) xs 0.
  Definition cache (s:file) := lookup (map s registers).
  Lemma get s r : cache s r = s r.
  Proof. destruct r; reflexivity. Qed.
  Lemma cache_eq s t : (forall r, s r = t r) -> cache s = cache t.
  Proof. intro E. unfold cache. f_equal. apply map_ext,E. Qed.
  Definition saved (s:bank) : file := cache (fun r => Bits.to_N (ContextEnv.(getenv) s r)).
  Lemma get_saved s r : saved s r = Bits.to_N (ContextEnv.(getenv) s r).
  Proof. apply get. Qed.
  Definition sampled (p:inputs) : pins := fun i => Bits.to_N (p i).
  Definition numeric {n} s p (e:Hardware.signal n) :=
    Bits.to_N (Combinational.eval s p e).
  Record signal (n:nat) := Wire {
    raw : Hardware.signal n;
    compute : file -> pins -> N;
    correct : forall s p, numeric s p raw = compute (saved s) (sampled p)
  }.
  Arguments Wire {_} _ _ _.
  Arguments raw {_} _.
  Arguments compute {_} _.
  Arguments correct {_} _ _ _.
  Definition bit := signal 1.
  Definition rd r := Wire (Hardware.rd r) (fun s _ => s r) (fun s _ => eq_sym (get_saved s r)).
  Definition pin i := Wire (Hardware.pin i) (fun _ p => p i) (fun _ _ => eq_refl).
  Definition lit n v := Wire (Hardware.lit n v) (fun _ _ => clip n v)
    (fun _ _ => Bits.to_N_of_N_mod _ _).
  Definition low := lit 1 0.
  Definition high := lit 1 1.
  Lemma ite n s p c (a b:Hardware.signal n) :
    numeric s p (Hardware.mux c a b) =
    if truth (numeric s p c) then numeric s p a else numeric s p b.
  Proof.
    unfold numeric. rewrite test.
    cbn [Hardware.mux Combinational.eval].
    now destruct (Bits.single (Combinational.eval s p c)).
  Qed.
  Definition mux {n} (c:bit) (a b:signal n) : signal n.
  Proof.
    refine (Wire (Hardware.mux (raw c) (raw a) (raw b))
      (fun s p => if truth (compute c s p) then compute a s p else compute b s p) _).
    intros s p. now rewrite ite,!correct.
  Defined.
  Definition unary {i n} (f:Hardware.signal i -> Hardware.signal n) (fn:N->N)
    (pr:forall s p a, numeric s p (f a) = fn (numeric s p a)) (a:signal i) : signal n.
  Proof.
    refine (Wire (f (raw a)) (fun s p => fn (compute a s p)) _).
    intros s p. now rewrite pr,correct.
  Defined.
  Definition binary {i j n} (f:Hardware.signal i -> Hardware.signal j -> Hardware.signal n)
    (fn:N->N->N) (pr:forall s p a b, numeric s p (f a b) = fn (numeric s p a) (numeric s p b))
    (a:signal i) (b:signal j) : signal n.
  Proof.
    refine (Wire (f (raw a) (raw b)) (fun s p => fn (compute a s p) (compute b s p)) _).
    intros s p. now rewrite pr,!correct.
  Defined.
  Definition inv {n} := unary (@Hardware.inv n) (fun x => white n - x)
    (fun s p a => Bits.to_N_neg n (Combinational.eval s p a)).
  Definition cut {n} off len := unary (@Hardware.cut n off len) (field off len)
    (fun s p a => slice n off len (Combinational.eval s p a)).
  Definition band {n} := binary (@Hardware.band n) N.land (fun s p a b =>
    and_ok n (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition bor {n} := binary (@Hardware.bor n) N.lor (fun s p a b =>
    or_ok n (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition bxor {n} := binary (@Hardware.bxor n) N.lxor (fun s p a b =>
    xor_ok n (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition plus {n} := binary (@Hardware.plus n) (fun a b => clip n (a + b)) (fun s p a b =>
    Bits.to_N_plus (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition minus {n} := binary (@Hardware.minus n) (fun a b => clip n (modulus n + a - b))
    (fun s p a b => Bits.to_N_minus (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition eqs {n} := binary (@Hardware.eqs n) (fun x y => flag (x =? y))
    (fun s p a b => eq_ok n false (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition nes {n} := binary (@Hardware.nes n) (fun x y => flag (negb (x =? y)))
    (fun s p a b => eq_ok n true (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition cmp {n} sg c := binary (@Hardware.cmp n sg c)
    (fun x y => flag (Words.compare n sg c x y)) (fun s p a b =>
    compare_ok n sg c (Combinational.eval s p a) (Combinational.eval s p b)).
  Definition cat {n m} := binary (@Hardware.cat n m) (fun a b => a * modulus m + b)
    (fun s p a b => Bits.to_N_app (Combinational.eval s p a) (Combinational.eval s p b)).

  Definition apply_patch {n} (op:option (Hardware.signal n->Hardware.signal n)) x :=
    match op with Some f => f x | None => x end.
  Definition effect (a:Hardware.patch) r := apply_patch (a r).
  Record patch := Edit {
    original : Hardware.patch;
    run : file -> pins -> reg -> N -> N;
    implements : forall s p r x, numeric s p (effect original r x) =
        run (saved s) (sampled p) r (numeric s p x)
  }.
  Definition skip := Edit Hardware.skip (fun _ _ _ x => x) (fun _ _ _ _ => eq_refl).
  Definition put r (v:signal (width r)) : patch.
  Proof.
    refine (Edit (Hardware.put r (raw v))
      (fun s p i x => if reg_eq_dec r i then compute v s p else x) _).
    intros s p i x. unfold effect,Hardware.put.
    destruct (reg_eq_dec r i) as [E|]; [destruct E; apply correct|reflexivity].
  Defined.
  Lemma merge a b r x :
    effect (Hardware.both a b) r x = effect b r (effect a r x).
  Proof. unfold effect,Hardware.both. now destruct (a r),(b r). Qed.
  Definition both (a b:patch) : patch.
  Proof.
    refine (Edit (Hardware.both (original a) (original b))
      (fun s p r x => run b s p r (run a s p r x)) _).
    intros s p r x. now rewrite merge,!implements.
  Defined.
  Lemma choose s p c a b r x :
    numeric s p (effect (Hardware.either c a b) r x) =
    if truth (numeric s p c) then numeric s p (effect a r x) else numeric s p (effect b r x).
  Proof.
    unfold effect,Hardware.either. destruct (a r),(b r);
      cbn [apply_patch]; try apply ite. now destruct (truth _).
  Qed.
  Definition either (c:bit) (a b:patch) : patch.
  Proof.
    refine (Edit (Hardware.either (raw c) (original a) (original b))
      (fun s p r x => if truth (compute c s p) then run a s p r x else run b s p r x) _).
    intros s p r x. now rewrite choose,correct,!implements.
  Defined.
  Definition execute a s p r := run a s p r (s r).
  Lemma action s p a r :
    numeric s p (Hardware.value (original a) r) = execute a (saved s) (sampled p) r.
  Proof.
    unfold execute. rewrite (get_saved s r).
    exact (implements a s p r (Hardware.rd r)).
  Qed.
  Definition reset : patch.
  Proof.
    refine (Edit Processor.reset (fun _ _ _ _ => 0) _).
    intros s p r x. destruct r;reflexivity.
  Defined.
End Mirror.
