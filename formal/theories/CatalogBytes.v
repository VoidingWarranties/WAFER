(* SPDX-License-Identifier: Apache-2.0 *)
(* Read the exact catalog supplied to the boot ROM. Each nine-word
   header is followed (after all headers) by its strings and, for
   functions, its parameter bytes. Reject noncanonical offsets. *)
From WAFER Require Export Journal.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Import Reader Consumption.
Module CatalogBytes.
  Local Open Scope N_scope.
  Module U:=Claims.
  Module D:=Declarations.
  Definition word:=let! bs:=many 4 byte in ret (Transactions.unpack bs).
  Definition header:=many 9 word.
  Definition locate off:read unit:=let! x:=here in check (x=?off).
  Definition label off n :=
    let! _:=locate off in let! bs:=many (N.to_nat n) Utf8.octet in
    let! _:=check (Utf8.valid (map Byte.to_N bs)) in ret bs.
  Definition scalar t z :=
    match t with
    | T_i32=>VAL_int32 (Wasm_int.Int32.repr (Z.of_N z))
    | T_i64=>VAL_int64 (Wasm_int.Int64.repr (Z.of_N z))
    | T_f32=>VAL_float32 (Float32.of_bits (Int.repr (Z.of_N z)))
    | T_f64=>VAL_float64 (Float.of_bits (Int64.repr (Z.of_N z))) end.
  Definition global a b lo hi : read U.object :=
    match Expression.blocktype a with
    | Some (Some t)=>
      let z:=lo+hi*2^32 in let v:=scalar t z in
      let! _:=check ((b<=?1) && (Linear.raw v=?z)) in
      ret (U.Global (Build_global (if b=?0 then MUT_immut else MUT_mut) v))
    | _=>Reader.fail end.
  Definition sized_object (k:datatypes.limits->U.object) cap lo flag hi d :=
    let! _:=check ((d=?0) &&
      (if flag=?0 then (hi=?0) && (lo<=?cap)
       else (flag=?1) && (lo<=?hi) && (hi<=?cap))) in
    ret (k (Build_limits lo (if flag=?0 then None else Some hi))).
  Definition object tag a b c d : read U.object :=
    match tag with
    | 0=>let! _:=locate a in let! ps:=many (N.to_nat b) D.valtype in
      let! rs:=D.option_read (Expression.blocktype c) in
      let! _:=check (d=?0) in ret (U.Function (Tf ps (match rs with Some r=>[r]|_=>[] end)))
    | 1=>sized_object U.Table (2^32-1) a b c d
    | 2=>sized_object U.Memory 65536 a b c d
    | 3=>global a b c d
    | _=>Reader.fail end.
  Definition entry ws : read (Catalog.label*U.object) :=
    match ws with
    | [i;n;j;m;t;a;b;c;d]=>
      let! x:=label i n in let! y:=label j m in
      let! v:=object t a b c d in ret (x,y,v)
    | _=>Reader.fail end.
  Fixpoint payload hs : read U.env :=
    match hs with
    | []=>ret []
    | h::hs=>let! a:=entry h in let! e:=payload hs in ret (a::e) end.
  Definition decode n xs :=
    if 36*n<=?D.len xs then
      Reader.run (let! hs:=many (N.to_nat n) header in payload hs) xs
    else None.
  Lemma size hs a e z :
    payload hs a=Some (e,z) -> length e=length hs.
  Proof.
    revert a e. induction hs as [|h hs IH];intros a e H;[now inversion H|].
    apply then_read in H as [v [b [_ H]]].
    apply then_read in H as [ys [c [P H]]]. inversion H;subst. cbn [length].
    now rewrite (IH b _ P).
  Qed.
  Lemma count n xs e : decode n xs=Some e -> D.len e=n.
  Proof.
    unfold decode,Reader.run. destruct (36*n<=?D.len xs);[|discriminate].
    destruct (bind _ _ _) as [[ys [z [|v vs]]]|] eqn:E;try discriminate.
    intro H;inversion H;subst ys. apply then_read in E as [hs [b [R K]]].
    unfold D.len. rewrite (size _ _ _ _ K),(many_length _ _ _ _ _ R),N2Nat.id. reflexivity.
  Qed.
End CatalogBytes.
