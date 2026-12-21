(* SPDX-License-Identifier: Apache-2.0 *)
(* Boot the executable record store from raw candidate and catalog
   bytes. Tail-recursive sparse input packing skips unwritten zeros. *)
From WAFER Require Export RamRead BootSeed.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module BootRam.
  Local Open Scope N_scope.
  Local Opaque BootSource.rom BootSeed.file.
  Fixpoint sparse a (xs:list N) (acc tail:Snapshot.store):=
    match xs with
    | []=>rev_append acc tail
    | x::xs=>sparse (a+1) xs (if x=?0 then acc else (4,a,x)::acc) tail end.
  Lemma pack a xs acc tail:sparse a xs acc tail=rev acc++(Rows.sparse a xs++tail).
  Proof.
    revert a acc. induction xs as [|x xs IH];intros a acc.
    - exact (rev_append_rev _ _).
    - cbn [sparse Rows.sparse]. rewrite IH. destruct (x=?0);[reflexivity|].
      cbn [rev]. rewrite <-app_assoc. reflexivity.
  Qed.
  Definition heap x y:=
    let bs:=BootSeed.datum BootSeed.file in
    sparse 1024 (map Linear.octet (BootSparse.payload bs)) []
      (sparse BootMemory.low x [] (sparse BootMemory.mid y [] [])).
  Theorem bytes x y:heap x y=BootSparse.heap (BootSeed.datum BootSeed.file) x y.
  Proof.
    unfold heap,BootSparse.heap.
    generalize (map Linear.octet (BootSparse.payload (BootSeed.datum BootSeed.file))) as initial. intro init.
    rewrite !pack. cbn [rev app]. rewrite app_nil_r,app_assoc. reflexivity.
  Qed.
  Definition start x n y:=IndexRam.load (BootSeed.prefix BootSeed.file
      [Declarations.len x;n;Declarations.len y] (heap x y)).
  Definition layout:=IndexRam.program BootSource.rom [0].
  Definition device:=RamPort.device layout.
  Local Notation cpu:=(BootLaunch.machine BootSeed.file).
  Theorem initial x n y:BootMemory.blob x -> n<2^32 -> BootMemory.blob y ->
    IndexRam.models (start x n y) (image (cpu x n y)).
  Proof.
    intros X N Y. rewrite (BootSeed.exact _ _ _ X Y).
    unfold BootSeed.seed,BootSeed.build,start. rewrite (BootLaunch.args _ _ _ X N Y),bytes.
    apply IndexRam.exact.
  Qed.
  Theorem service x n y:RamPort.refines IndexRam.models device (Driver.local_port (cpu x n y)).
  Proof.
    change (RamPort.refines IndexRam.models device
      (Snapshot.closed BootSource.rom (BootSeed.writable BootSeed.file))).
    rewrite (proj2 (proj2 (proj2 BootSeed.static))). apply RamPort.closed.
  Qed.
End BootRam.
