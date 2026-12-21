(* SPDX-License-Identifier: Apache-2.0 *)
(* Little-endian interface to an unrolled clock edge. The 35 state
   fields occupy 623 logical slots. Four redundant bits of the saved
   LEB return address project onto the three surviving flip-flops. *)
From WAFER Require Export Symbolic.
From Coq Require Import List.
Import Blast Processor Combinational ListNotations.
Module Pins.
  Fixpoint offset (r:reg) rs :=
    match rs with
    | [] => 2
    | s :: tail => if reg_eq_dec r s then 2 else width s + offset r tail
    end.
  Definition port (i:input) :=
    match i with UI => 625 | UIO => 633 | RstN => 641 | Ena => 642 end.
  Definition pad i j := 2 * (port i + j).
  Definition qwire r j :=
    let named k := 2 * (offset r fields + k) in
    match r with
    | LebReturn => match j with 2 => named 0 | 4 => named 3 | 5 => named 1
                           | 6 => 1 | _ => named j end
    | _ => named j
    end.
  Definition pads := [UI; UIO; RstN; Ena].
  Fixpoint pack {T} n (f:nat -> T) k : vect T n :=
    match n return vect T n with
    | 0 => vect_nil
    | S n => vect_cons (f k) (pack n f (S k))
    end.
  Section Inputs.
    Context {T:Type} (read:nat -> T).
    Definition pin i := pack (input_width i) (fun j => read (pad i j)) 0.
    Definition q r := pack (width r) (fun j => read (qwire r j)) 0.
    Definition next (a:Algebra T) r :=
      Symbolic.symbolic a q pin (result r).
    Definition outputs (a:Algebra T) :=
      flat_map (fun r => vect_to_list (next a r)) registers.
  End Inputs.
  Definition slots := flat_map (fun r => vect_to_list (q (fun n => n) r)) fields.
  Example pin_count :
    List.length slots = 623 /\ List.length (nodup N.eq_dec (map N.of_nat (filter (fun n => negb (Nat.eqb n 1)) slots))) = 619.
  Proof. vm_compute. split; reflexivity. Qed.
End Pins.
