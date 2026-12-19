(* SPDX-License-Identifier: Apache-2.0 *)
(* Canonical ASCII AIGER spelling and terminal map, including all
   three symbol tables. AIGER pin flags[0] is Verilog flags[2]. *)
From Sable Require Export Aiger Format.
From Sable Require Import GuardData.
From Coq Require Import String DecimalString List Bool ZArith Uint63.
Import ListNotations Format.
Module GuardFile.
  Local Open Scope string_scope.
  Local Open Scope list_scope.
  Local Open Scope uint63_scope.
  Definition cell x:=(x land 2097151,x >> 21).
  Definition chip:=Aiger.Net 87 180 132 (Cut.as_list cell GuardData.cells)
    (Cut.as_list (fun x=>x) GuardData.ports).
  Definition bytes:=Cut.as_list (fun x=>x) GuardData.aag.
  Definition dec (x:int):=ascii (NilZero.string_of_uint (N.to_uint (Z.to_N (to_Z x)))).
  Definition number n:=dec (Cut.code n).
  Definition spaced (ns:list int):=match ns with []=>nl
    | x::xs=>dec x++flat_map (fun y=>32::dec y) xs++nl end.
  Definition series {T} (xs:list T) (fn:nat->T->text):=
    flat_map (fun '(i,x)=>fn i x) (combine (seq 0 (List.length xs)) xs).
  Definition names prefix (spec:list (string*nat)):=
    let labels:=flat_map (fun '(s,n)=>if Nat.eqb n 1 then [ascii s]
        else map (fun i=>ascii s++[91]++number i++[93]) (seq 0 n)) spec in
    series labels (fun i s=>ascii prefix++number i++[32]++s++nl).
  Definition pins:=
    [("clk",1%nat);("cold_n",1%nat);("sealed",1%nat);("prepared",1%nat);
     ("prepare_ok",1%nat);("has_start",1%nat);("launch",1%nat);("tx",8%nat);
     ("flags",6%nat);("req_ready",1%nat);("req_fault",1%nat);("resp_data",64%nat)].
  Definition latches:=
    [("done",1%nat);("status",8%nat);("header",8%nat);("fetching",1%nat);
     ("address",32%nat);("mode",4%nat);("beat",3%nat);("idx",3%nat);
     ("partial",64%nat);("response",56%nat)].
  Definition outputs:=
    [("rx",8%nat);("handshake",2%nat);("core_rst_n",1%nat);("boot_bank",1%nat);
     ("start_bank",1%nat);("preparing",1%nat);("published",1%nat);("ready",1%nat);
     ("aborted",1%nat);("done",1%nat);("status",8%nat);("req_valid",1%nat);
     ("req_header",8%nat);("req_fetch",1%nat);("req_addr",32%nat);("req_data",64%nat)].
  Definition symbols:=names "i" pins++names "l" latches++names "o" outputs.
  Definition listing w:=
    let count:=Aiger.inputs w in let regs:=Aiger.latches w in
    let slots:=Aiger.entry w in let ends:=Aiger.terminals w in
    ascii "aag "++spaced (map Cut.code [Aiger.depth w;count;regs;Aiger.outputs w;
      List.length (Aiger.gates w)])++
    flat_map (fun i=>spaced [2*Cut.code i]) (seq 1 count)++
    series (firstn regs ends) (fun i d=>let q:=2*Cut.code (S count+i) in spaced [q;d;q])++
    flat_map (fun i=>spaced [i]) (skipn regs ends)++
    series (Aiger.gates w) (fun i g=>spaced [2*Cut.code (S slots+i);fst g;snd g])++
    symbols.
  Lemma reflects xs ys: equal xs ys=true -> xs=ys.
  Proof.
    revert ys. induction xs as [|x xs IH];intros [|y ys];try reflexivity;try discriminate.
    cbn [equal]. rewrite andb_true_iff,Uint63.eqb_spec. intros [-> E]. now rewrite (IH _ E).
  Qed.
  Theorem exact: bytes=listing chip.
  Proof. apply reflects. vm_compute. reflexivity. Qed.
  Theorem acyclic: Aiger.valid chip=true.
  Proof. vm_compute. reflexivity. Qed.
End GuardFile.
