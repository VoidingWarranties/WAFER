(* SPDX-License-Identifier: Apache-2.0 *)
(* A single recursion over the sum of the lengths, for the standard
   library's nested merge of two block-journal streams. *)
From Coq Require Import List NArith.
Module TreeCombine.
  Definition item:=(N*N*N)%type.
  Definition before (x y:item):=N.leb (snd (fst x)) (snd (fst y)).
  Fixpoint steps n (xs ys:list item):= match xs,ys with
    | nil,_=>ys
    | _,nil=>xs
    | x::l,y::r=>match n with
      | O=>nil
      | S k=>if before x y then x::steps k l ys else y::steps k xs r end end.
  Definition merge xs ys:=steps (length xs+length ys) xs ys.
End TreeCombine.
