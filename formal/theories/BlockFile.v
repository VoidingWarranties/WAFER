(* SPDX-License-Identifier: Apache-2.0 *)
(* Directly indexed blocks, including streams larger than the primitive
   array bound. The last block stores at most six padding octets. *)
From WAFER Require Export Format.
From Coq Require Import List ZArith.
Import ListNotations Format.
Module BlockFile.
  Local Open Scope uint63_scope.
  Record file := File { bytes : PArray.array words; limit : int }.
  Definition pack xs n := File (array_of (PArray.make 0 0) xs) n.
  Definition octet f i :=
    let k := i / 7 in
    let v := PArray.get (PArray.get (bytes f) (k >> 14)) (k land 16383) in
    (v >> ((i mod 7) * 8)) land 255.
  Fixpoint take f p (n:nat) : text :=
    match n with O => [] | S k => octet f p :: take f (p+1) k end.
  Fixpoint lengths f n i remaining :=
    match n with
    | O => remaining =? 0
    | S k => let size := if remaining <? 16384 then remaining else 16384 in
      (0 <? size) && (PArray.length (PArray.get (bytes f) i) =? size) &&
      lengths f k (i+1) (remaining-size)
    end.
  Definition exact f := lengths f (Z.to_nat (to_Z (PArray.length (bytes f)))) 0 ((limit f+6)/7).
End BlockFile.
