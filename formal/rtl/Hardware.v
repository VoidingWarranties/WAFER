(* SPDX-License-Identifier: Apache-2.0 *)
(* WAFER's bit-vector library. All signals are intrinsically typed Kôika
   actions. There is no combinational foreign function other than a pin
   read. The three observation fields are cut at their D inputs to expose
   combinational pins. No functional expression reads an observation. *)
From Coq Require Export List NArith String.
Require Export Koika.Frontend.
Import ListNotations SigNotations PrimTyped TypedSyntax.

Inductive reg :=
  | State | Resume | LebReturn | Status | Op | PC | Aux | Pages | MaxPages
  | SP | FP | CP | BP | Y | Condition | Arity | Header | Address | Data | Step
  | HighGroup | Groups
  | NState | A | B | C | EA | EB | Sign | Subtract | Sticky | Count | Hits | Done | Fault
  | Out | IO | OE.

Definition width r :=
  match r with
  | State | Resume | LebReturn | Count | Hits => 7
  | Status | Op | Header | Out | IO | OE => 8
  | PC | Aux | Address => 32
  | Pages | MaxPages => 17
  | SP | FP => 16
  | CP | BP => 15
  | Y | Data | A | B | C => 64
  | Step => 3 | HighGroup => 6 | Groups => 4 | NState => 5
  | EA | EB => 13 | Fault => 2
  | Condition | Arity | Sign | Subtract | Sticky | Done => 1
  end.
Definition observation r :=
  match r with Out | IO | OE => true | _ => false end.
Definition R r := bits_t (width r).
#[global] Instance finite_regs : FiniteType reg.
Proof. FiniteType_t. Defined.
Scheme Equality for reg.
Definition registers := @finite_elements reg finite_regs.
Example state_bits :
  List.fold_left Nat.add
    (List.map width (List.filter (fun r => negb (observation r)) registers)) 0 = 623.
Proof. vm_compute; reflexivity. Qed.

Inductive input := UI | UIO | RstN | Ena.
Definition input_width i := match i with UI | UIO => 8 | _ => 1 end.
Definition Sigma i : ExternalSignature := {$ unit_t ~> bits_t (input_width i) $}.
Definition action := TypedSyntax.action unit string string R Sigma [].
Definition signal n := action (bits_t n).
Definition bit := signal 1.
Definition rd r : signal (width r) := Read P0 r.
Definition lit n (v : N) : signal n := Const (tau := bits_t n) (Bits.of_N n v).
Definition pin i : signal (input_width i) := ExternalCall i (lit 0 0).
Definition low := lit 1 0.
Definition high := lit 1 1.
Definition mux {n} (p : bit) (t f : signal n) : signal n := If p t f.
Definition inv {n} (a : signal n) : signal n := Unop (Bits1 (Not n)) a.
Definition band {n} (a b : signal n) : signal n := Binop (Bits2 (And n)) a b.
Definition bor {n} (a b : signal n) : signal n := Binop (Bits2 (Or n)) a b.
Definition bxor {n} (a b : signal n) : signal n := Binop (Bits2 (Xor n)) a b.
Definition plus {n} (a b : signal n) : signal n := Binop (Bits2 (Plus n)) a b.
Definition minus {n} (a b : signal n) : signal n := Binop (Bits2 (Minus n)) a b.
Definition inc {n} (x : signal n) := plus x (lit n 1).
Definition dec {n} (x : signal n) := minus x (lit n 1).
Definition eqs {n} (a b : signal n) : bit := Binop (Bits2 (EqBits n false)) a b.
Definition nes {n} (a b : signal n) : bit := Binop (Bits2 (EqBits n true)) a b.
Definition cmp {n} (s : bool) rel (a b : signal n) : bit :=
  Binop (Bits2 (Compare s rel n)) a b.
Definition cat {n m} (a : signal n) (b : signal m) : signal (m + n) :=
  Binop (Bits2 (Concat n m)) a b.
Definition cut {n} off sz (a : signal n) : signal sz :=
  Unop (Bits1 (Slice n off sz)) a.
Definition bits_lo {n} len (a : signal n) := cut 0 len a.
Definition atbit {n} i (a : signal n) := cut i 1 a.
Definition pad {n} k (a : signal n) := cat (lit k 0) a.
Definition zeros {n} k (a : signal n) := cat a (lit k 0).
Definition fill n (b : bit) : signal n := mux b (inv (lit n 0)) (lit n 0).
Definition nonzero {n} (a : signal n) := nes a (lit n 0).
Definition full {n} (a : signal n) := eqs a (inv (lit n 0)).
Definition is {n} (a : signal n) v := eqs a (lit n v).
Definition among {n} (a : signal n) vs :=
  List.fold_right (fun v c => bor (is a v) c) low vs.
Definition between {n} (a : signal n) lo hi :=
  band (cmp false cGe a (lit n lo)) (cmp false cLe a (lit n hi)).
Definition cases {n m} (a : signal n) (rows : list (N * signal m)) (d : signal m) :=
  List.fold_right (fun row b => mux (is a (fst row)) (snd row) b) d rows.

(* Updates are simultaneous reads with last-assignment priority. Only one
   Kôika write per register is emitted. An untouched field contributes no mux. *)
Definition patch := forall r, option (signal (width r) -> signal (width r)).
Definition skip : patch := fun _ => None.
Definition put (r : reg) (v : signal (width r)) : patch :=
  fun s => match reg_eq_dec r s with
           | left e => Some (fun _ => eq_rect r (fun i => signal (width i)) v s e)
           | right _ => None
           end.
Definition putn (r : reg) n := put r (lit (width r) n).
Definition both (a b : patch) : patch :=
  fun r => match a r, b r with
           | None, q | q, None => q
           | Some f, Some g => Some (fun v => g (f v))
           end.
Definition seqp (l : list patch) : patch := List.fold_right both skip l.
Definition either (p : bit) (a b : patch) : patch :=
  fun r => match a r, b r with
           | None, None => None
           | Some f, None => Some (fun x => mux p (f x) x)
           | None, Some g => Some (fun x => mux p x (g x))
           | Some f, Some g => Some (fun x => mux p (f x) (g x))
           end.
Definition when_ p a := either p a skip.
Definition switch {n} (a : signal n) (rows : list (N * patch)) (d : patch) :=
  List.fold_right (fun row b => either (is a (fst row)) (snd row) b) d rows.
Definition value (p : patch) r : signal (width r) :=
  match p r with None => rd r | Some f => f (rd r) end.
Definition emit (p : patch) (fields : list reg) : action unit_t :=
  List.fold_right (fun r tail => Seq (Write P0 r (value p r)) tail) (lit 0 0) fields.

Declare Scope hw_scope.
Infix "&&&" := band (at level 40, left associativity) : hw_scope.
Infix "|||" := bor (at level 50, left associativity) : hw_scope.
Infix "^^^" := bxor (at level 41, left associativity) : hw_scope.
Infix "+!" := plus (at level 38, left associativity) : hw_scope.
Infix "-!" := minus (at level 38, left associativity) : hw_scope.
Infix "+++" := cat (at level 37, right associativity) : hw_scope.
Infix "==?" := eqs (at level 39, no associativity) : hw_scope.
Infix "!=?" := nes (at level 39, no associativity) : hw_scope.
