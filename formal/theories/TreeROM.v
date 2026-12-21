(* SPDX-License-Identifier: Apache-2.0 *)
(* The concrete little-endian ROM has one pair per 64-bit word. Each
   half is a reference to a strictly earlier entry. Entry zero is
   implicit and denotes T. The root is the last entry. *)
From WAFER Require Export TreeSearch.
From Coq Require Import Uint63 ZArith Bool.
From Coq Require PArray.
Module TreeROM.
  Import Sapling.
  Local Open Scope uint63_scope.
  Definition image:=PArray.array int.
  Definition low w:=w land 4294967295.
  Definition high w:=w >> 32.
  Fixpoint load (rom:image) n i (ram:PArray.array tree):option tree:=
    match n with
    | O=>Some (PArray.get ram i)
    | S k=>
      let w:=PArray.get rom i in
      let l:=low w in let r:=high w in
      if (l<=?i) && (r<=?i) then
        load rom k (i+1)
          (PArray.set ram (i+1) (P (PArray.get ram l) (PArray.get ram r)))
      else None end.
  Definition decode (rom:image):option tree:=
    let n:=PArray.length rom in
    if (0<?n) && (n<=?65535) then
      load rom (Z.to_nat (to_Z n)) 0 (PArray.make (n+1) T)
    else None.
  Definition check rom p:=
    match decode rom with None=>false | Some u=>TreeSearch.same u p end.
  Theorem exact rom p:check rom p=true <-> decode rom=Some p.
  Proof.
    unfold check. destruct (decode rom);[rewrite TreeSearch.equal|];split;congruence.
  Qed.
  Example singleton:decode (PArray.make 1 0)=Some (P T T).
  Proof. reflexivity. Qed.
  Example forward:decode (PArray.make 1 1)=None.
  Proof. reflexivity. Qed.
  Example cycle:decode (PArray.make 2 4294967296)=None.
  Proof. reflexivity. Qed.
End TreeROM.
