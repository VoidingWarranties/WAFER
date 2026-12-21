(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export States.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope hw_scope.

Module IntUnit.
  Definition comparing := le op 0x66.
  Definition wide :=
    mux comparing (ge op 0x50) (ge op 0x79 &&& inv (opcodes [0xa7;0xad;0xbc;0xbe])).
  Definition lhs := choose64 wide x.
  Definition rhs := choose64 wide y.
  Definition sx := signbit wide x.
  Definition sy := signbit wide y.
  Definition fn := bits_lo 5 (op -! mux comparing
     (mux wide (lit 8 0x50) (lit 8 0x45)) (mux wide (lit 8 0x79) (lit 8 0x67))).
  Definition signed_div := inv (atbit 0 fn).
  Definition negate_x := signed_div &&& sx.
  Definition negate_y := signed_div &&& sy.
  Definition negate_result := signed_div &&& mux (ge fn 8) sx (sx ^^^ sy).
  (* Only div_s traps for MIN / -1. rem_s returns zero. *)
  Definition overflow := is fn 6 &&&
    mux wide (is x 0x8000000000000000 &&& full y)
             (is (bits_lo 32 x) 0x80000000 &&& full (bits_lo 32 y)).
  Definition div_fault :=
    mux (is rhs 0) (lit 2 1) (mux overflow (lit 2 2) (lit 2 0)).
  Definition predicate (total : signal 65) :=
    let eq := is (bits_lo 64 total) 0 in
    let lt := inv (atbit 64 total) in
    let slt := mux (sx !=? sy) sx lt in
    cases fn [(1,eq);(2,inv eq);(3,slt);(4,lt);
              (5,inv eq &&& inv slt);(6,inv eq &&& inv lt);
              (7,eq ||| slt);(8,eq ||| lt);(9,inv slt)] (inv lt).
  Definition direct :=
    mux (ge op 0xa7)
      (mux (opcode 0xac) (fill 32 (atbit 31 x) +++ bits_lo 32 x) x)
      (mux comparing (pad 63 (is lhs 0))
        (cases fn [(10,x &&& y);(11,x ||| y)] (x ^^^ y))).
End IntUnit.
