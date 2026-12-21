(* SPDX-License-Identifier: Apache-2.0 *)
(* Fuse straight-line regions of the evaluator between fetch and return.
   Keep the physical order of allocations and use all references as
   collector roots at the actual allocation step. *)
From WAFER Require Export ArenaCopy.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Module ArenaCode.
  Import ArenaWord ArenaHeap.
  Local Open Scope uint63_scope.
  Inductive tag:=Env | Lit | Left | Right | Pair | Bind | App | Test.
  Inductive frame:=Base | Head | Tail | Make | LetIn | Apply | Choose | Made | Applied.
  Definition number x:N:=match x with
    | Base=>0 | Head=>1 | Tail=>2 | Make=>3 | LetIn=>4
    | Apply=>5 | Choose=>6 | Made=>7 | Applied=>8 end.
  Definition kind a b c:=
    if a:bool then
      if b:bool then (if c:bool then Env else Lit)
      else (if c then Left else Right)
    else if b then (if c then Pair else Bind) else (if c then App else Test).
  Definition fetch b p:=
    let '(a,i):=lookup b p in
    let '(u,j):=lookup b i in
    let '(v,k):=lookup b j in
    if (p=?0) || (i=?0) || (j=?0) then None
    else Some (kind (a=?0) (u=?0) (v=?0),k).
  Definition collect b:=(free b=?8388608) || ((free b land 65535)=?0).
  Definition reserve b ds:=if collect b then
    let a:=ArenaCopy.copy b ds in (ArenaCopy.dest a,map (ArenaCopy.locate a) ds)
    else (b,ds).
  Definition alloc b ds:=
    let '(a,xs):=reserve b ds in
    if fits a then match xs with
    | l::r::ys=>Some (extend a l r,free a,ys)
    | _=>None end else None.
  Inductive phase:=Fetch | Return | Finish.
  Record state:=State {
    pc:phase;
    mem:bank;
    data:list int;
    words:list frame;
    height:int;
    elapsed:int }.
  Definition initial b ds:=State Fetch b ds [Base] 3 1.
  Definition dual t:=match t with Pair=>Make|Bind=>LetIn|App=>Apply|_=>Choose end.
  Definition enter b ds rs h n:=match ds:list int with
    | p::s::tail=>match fetch b p with
      | Some (t,k)=>match t with
        | Env=>Some (State Return b (s::tail) rs (h-1) (n+4))
        | Lit=>Some (State Return b (k::tail) rs (h-1) (n+4))
        | Left=>Some (State Fetch b (k::s::tail) (Head::rs) (h+1) (n+4))
        | Right=>Some (State Fetch b (k::s::tail) (Tail::rs) (h+1) (n+4))
        | _=>if k=?0 then None else
          let '(x,y):=lookup b k in
          Some (State Fetch b (x::s::y::s::tail) (dual t::rs) (h+3) (n+7))
        end
      | None=>None end
    | _=>None end.
  Definition jump b ds rs h n a:=match ds:list int with
    | x::y::z::tail=>Some (State Fetch b (y::z::x::tail) (a::rs) h (n+3))
    | _=>None end.
  Definition bind b x y z ds rs h n:=
    match alloc b (x::z::y::ds) with
    | Some (u,k,f::ts)=>Some (State Fetch u (f::k::ts) rs h n)
    | _=>None end.
  Definition leave b ds rs h n:=match rs:list frame with
    | Base::tail=>Some (State Finish b ds tail (h-1) (n+1))
    | Head::tail | Tail::tail=>match ds with
      | x::xs=>let '(l,r):=lookup b x in
          let y:=match rs with Head::_=>l|_=>r end in
          Some (State Return b (y::xs) tail (h-1) (n+2))
      | _=>None end
    | Make::tail=>jump b ds tail h n Made
    | Apply::tail=>jump b ds tail h n Applied
    | LetIn::tail=>match ds with
      | x::y::z::ts=>bind b x y z ts tail (h-2) (n+5)
      | _=>None end
    | Choose::tail=>match ds with
      | x::y::ts=>let '(l,r):=lookup b y in
          Some (State Fetch b ((if x=?0 then l else r)::ts) tail (h-2) (n+3))
      | _=>None end
    | Made::tail=>match ds with
      | x::y::ts=>match alloc b (y::x::ts) with
        | Some (u,k,vs)=>Some (State Return u (k::vs) tail (h-2) (n+3))
        | None=>None end
      | _=>None end
    | Applied::tail=>match ds with
      | x::f::ts=>bind b x (fst (lookup b f)) f ts tail (h-1) (n+6)
      | _=>None end
    | _=>None end.
  Definition safe q:=(height q<=?1048576) && (elapsed q<=?1152921504606846976).
  Definition step q:=if safe q then match pc q with
    | Fetch=>enter (mem q) (data q) (words q) (height q) (elapsed q)
    | Return=>leave (mem q) (data q) (words q) (height q) (elapsed q)
    | Finish=>None end else None.
  Definition compose (f g:state->option state) q:=match f q with
    | None=>None
    | Some r=>match pc r with Finish=>Some r|_=>g r end end.
  Fixpoint times (p:positive):state->option state:=
    match p with
    | xH=>step
    | xO x=>let f:=times x in compose f f
    | xI x=>let f:=times x in compose (compose f f) step end.
  Definition check b ds k:=match k:N with
    | 0%N=>false
    | Npos p=>match times p (initial b ds) with
      | Some q=>match pc q with Finish=>N.eqb (natural (elapsed q)) k|_=>false end
      | None=>false end end.
End ArenaCode.
