(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable counterpart of the original ordered ROM expansion,
   byte cache, two input vectors, catalog count and two final pairs. *)
From Sable Require Export ArenaCode.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaInput.
  Import ArenaWord ArenaHeap.
  Local Open Scope uint63_scope.
  Definition pair b x y:=if fits b then Some (extend b x y,free b) else None.
  Definition low w:=w land 4294967295.
  Definition upper w:=w >> 32.
  Fixpoint program (rom:A.array int) n i b (ptr:A.array int) :=
    match n with
    | O=>Some b
    | S m=>let w:=A.get rom i in let l:=low w in let r:=upper w in let j:=i+1 in
      if (l<=?i) && (r<=?i) && (j<?A.length ptr) && fits b then
        program rom m j (extend b (A.get ptr l) (A.get ptr r)) (A.set ptr j (free b))
      else None end.
  Definition image n (rom:A.array int):=
    let k:=A.length rom in
    if (0<?k) && (k<=?65535) && allowed n then
      program rom (num k) 0 (fresh n) (A.make (k+1) 0) else None.
  Fixpoint positive_value x b:=match x:positive with
    | xH=>Some (b,0)
    | xO y=>match positive_value y b with Some (m,j)=>pair m 0 j | _=>None end
    | xI y=>match positive_value y b with
      | Some (m,j)=>match pair m 0 0 with Some (t,k)=>pair t k j | _=>None end
      | _=>None end end.
  Definition amount x b:=match x:N with
    | 0%N=>Some (b,0)
    | Npos p=>match positive_value p b with Some (m,j)=>pair m 0 j|_=>None end end.
  Definition page:=N->int.
  Fixpoint cache n b:option (bank*page):=match n with
    | O=>Some (b,fun _=>0)
    | S k=>match cache k b with
      | Some (a,f)=>let j:=N.of_nat k in
        match amount j a with
        | Some (m,i)=>Some (m,fun x=>if N.eqb x j then i else f x)
        | _=>None end
      | _=>None end end.
  Fixpoint vector (f:page) xs b:=match xs:list N with
    | []=>Some (b,0)
    | x::ys=>match vector f ys b with
      | Some (m,j)=>pair m (f x) j
      | _=>None end end.
  Definition roots m i j a:=match pair m i a with
    | Some (x,s)=>pair x s j
    | _=>None end.
  Definition load b xs n ys:=match cache 256%nat b with
    | Some (m,f)=>match vector f xs m with
      | Some (h,i)=>match vector f ys h with
        | Some (v,j)=>match amount n v with
          | Some (r,a)=>roots r i j a
          | _=>None end
        | _=>None end
      | _=>None end
    | _=>None end.
  Definition input b xs n ys:=match load b xs n ys with
    | Some (a,x)=>Some (a,[free b-1;x])
    | None=>None end.
  Definition measure n rom xs count ys k:=
    match image n rom with Some b=>match input b xs count ys with
      | Some (a,ds)=>ArenaCode.check a ds k | _=>false end | _=>false end.
End ArenaInput.
