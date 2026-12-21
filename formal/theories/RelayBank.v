(* SPDX-License-Identifier: Apache-2.0 *)
(* Live object service for a shared instance. RAM for values and
   control frames is local to the invocation. Linear memory and
   globals use the module's original WasmCert store addresses. A
   callback can itself be a native function from a different module. *)
From WAFER Require Export RelayImage.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayBank.
  Import EchoHost RelayWorld Peripheral.
  Local Open Scope N_scope.
  Record invocation:=Invocation {before:calls; saved:store; callee:nat; values:list value}.
  Record bank:=Bank {events:calls; objects:store; slots:Snapshot.store; raised:option invocation}.
  Definition begin w g a:=Bank (history w) (live w) (RelayImage.initial (live w) g a) None.
  Definition peek (s:store) i j:=
    option_map Linear.raw (@sglob_val hf s i (N.to_nat j)).
  Definition assign (s:store) i j raw:=
    match @sglob hf s i (N.to_nat j) with
    | Some (Build_global MUT_mut v)=>
        let x:=CatalogBytes.scalar (typeof v) raw in
        if Linear.raw x=?raw then @supdate_glob hf s i (N.to_nat j) x else None
    | _=>None end.
  Definition first (s:store) i:=
    match @smem_ind hf s i with
    | Some j=>option_map (pair j) (nth_error (s_mems s) j)
    | None=>None end.
  Definition bytes (s:store) i a n:=
    match first s i with
    | Some (_,m)=>option_map (fun bs=>Transactions.unpack (map Linear.octet bs))
        (operations.load m a 0 n)
    | None=>None end.
  Definition replace (s:store) i (act:memory->option memory):=
    match first s i with
    | Some (j,m)=>option_map (fun b=>@upd_s_mem hf s (seq.set_nth b (s_mems s) j b)) (act m)
    | None=>None end.
  Definition push s i a n v:=replace s i (fun m=>operations.store m a 0 (Linear.encoded n v) n).
  Definition expand s i v:=replace s i (fun m=>
    let old:=mem_size m in if old<=?v then mem_grow m (v-old) else None).
  Definition fetch g b q:=
    let a:=address q in let n:=size q in let i:=allocation g in
    match raised b with
    | Some _=>None
    | None=>option_map (pair b) (match region q with
      | 4=>bytes (objects b) i a n
      | 5=>if Nat.eqb n 8 then peek (objects b) i a else None
      | _=>Snapshot.fetch (binary g) (slots b) q end)
    end.
  Fixpoint args m base ts:option (list value):=
    match ts with
    | []=>Some []
    | t::tail=>match Snapshot.get m 2 base with
      | Some raw=>let x:=CatalogBytes.scalar t raw in
        if Linear.raw x=?raw then option_map (cons x) (args m (base+1) tail) else None
      | _=>None end end.
  Definition decode g b idx base top:=
    let s:=objects b in
    match nth_error (RelayImage.addresses s (allocation g)) (N.to_nat idx) with
    | Some addr=>match nth_error (s_funcs s) addr with
      | Some f=>let '(Tf ps _):=@cl_type hf f in
        if base+Declarations.len ps=?top then
          option_map (Invocation (events b) s addr) (args (slots b) base ps)
        else None
      | None=>None end
    | None=>None end.
  Definition invoke x:=RelaySteps.invoke 512 (before x) (saved x) (callee x) (values x).
  Definition complete m idx x y u r:option bank:=
    match r with
    | result_values []=>Some (Bank y u (Mailbox.reply m idx 0) None)
    | result_values [v]=>Some (Bank y u (Mailbox.reply m idx (Linear.raw v)) None)
    | result_trap=>Some (Bank y u m (Some x))
    | _=>None end.
  Definition callback g b idx word:=
    match decode g b idx (Words.field 0 16 word) (Words.field 16 16 word) with
    | Some x=>match invoke x with
      | Some (y,u,r)=>complete (slots b) idx x y u r
      | None=>None end
    | None=>None end.
  Definition commit b (s:store):=Bank (events b) s (slots b) None.
  Definition change g b q v:=
    let a:=address q in let n:=size q in let i:=allocation g in
    let s:=objects b in match raised b with
    | Some _=>None
    | None=>match region q with
      | 0=>match Snapshot.change [] (slots b) q v with
        | Some m=>option_map (fun u=>Bank (events b) u m None) (expand s i v)
        | None=>None end
      | 4=>option_map (commit b) (push s i a n v)
      | 5=>if Nat.eqb n 8 then option_map (commit b) (assign s i a v) else None
      | 10=>if Nat.eqb n 8 then callback g b a v else None
      | _=>option_map (fun m=>Bank (events b) s m None) (Snapshot.change [] (slots b) q v)
      end end.
  Definition port g:=Port bank (fetch g) (change g).
End RelayBank.
