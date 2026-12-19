(* SPDX-License-Identifier: Apache-2.0 *)
(* WasmCert's only host import for this machine. Its state consists
   solely of the immutable-tree stack and return stack. *)
From Sable Require Export TreeWasm TreeSearch.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func properties.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeHost.
  Local Open Scope N_scope.
  Definition tree_dec (x y:Sapling.tree):{x=y}+{x<>y}.
  Proof.
    destruct (TreeSearch.same x y) eqn:E.
    - now left;apply TreeSearch.equal.
    - right. intro H. apply TreeSearch.equal in H. congruence.
  Defined.
  Definition store_dec (x y:TreeStore.store):{x=y}+{x<>y}.
  Proof.
    decide equality;apply list_eq_dec;[apply N.eq_dec|apply tree_dec].
  Defined.
  Definition same x y:=if store_dec x y then true else false.
  Lemma reflects:@eqtype.Equality.axiom TreeStore.store same.
  Proof. intros x y. unfold same. destruct (store_dec x y);constructor;assumption. Qed.
  Definition state:=@eqtype.Equality.Pack TreeStore.store (@eqtype.Equality.Mixin _ _ reflects).
  Definition signature:=Tf [T_i32] [T_i32].
  Definition word n:=Wasm_int.Int32.repr (Z.of_N n).
  Definition val n:=VAL_int32 (word n).
  Definition step (s:TreeStore.store) (m:EchoHost.store) t (_:unit) vs u result:=
    exists op z,op<256 /\ z<128 /\ t=signature /\ vs=[val op] /\
      TreeStore.move op s=Some (u,z) /\ result=Some (m,result_values [val z]).
  Definition service:host EchoHost.hf.
  Proof.
    refine (@Build_host EchoHost.hf state step _ _ _).
    - intros s t m f vs u w r [op [z [_ [_ [_ [_ [_ E]]]]]]].
      injection E as -> ->. apply store_extension_same.
    - intros s t m f vs u w r [op [z [_ [_ [_ [_ [_ E]]]]]]].
      injection E as -> ->. trivial.
    - intros s ps rs m f vs u w r _ [op [z [_ [_ [T [_ [_ E]]]]]]].
      injection E as -> ->. injection T as -> ->. reflexivity.
  Defined.
  Theorem replies s m op u z:op<256 -> z<128 -> TreeStore.move op s=Some (u,z) ->
    @host_application EchoHost.hf service s m signature tt [val op] u
      (Some (m,result_values [val z])).
  Proof. intros. exists op,z. now repeat split. Qed.
  Local Notation g:=TreeWasm.guest.
  Definition store:=HostModule.final g.
  Definition inst:=Allocation.fresh (HostModule.initial g) (HostModule.ast g) (HostModule.bindings g).
  Definition built:=Instantiate.built (HostModule.initial g) (HostModule.ast g)
    (HostModule.bindings g).
  Theorem admitted:
    Install.accepted service (HostModule.initial g) (HostModule.directory g)
      Receipt.cap TreeWasm.binary (HostModule.file g) (HostModule.imports g)
      (HostModule.exports g) (HostModule.bindings g) built.
  Proof.
    destruct TreeWasm.ready as [R [C _]].
    pose proof (HostModule.accepted _ R) as H. unfold HostModule.valid,HostLink.installed in H.
    rewrite C in H.
    exact (proj1 (Install.exact service (TreeStore.Store [] []) _ _ _ _ _) H).
  Qed.
  Definition local k:=Build_frame [val k] inst.
  Lemma lookup:List.nth_error (inst_funcs inst) 0=Some 0%nat.
  Proof. vm_compute. reflexivity. Qed.
  Lemma imported:List.nth_error (s_funcs store) 0=Some (FC_func_host signature tt).
  Proof. vm_compute. reflexivity. Qed.
  Definition byte_at off:=BI_load T_i32 (Some (Tp_i8,SX_U)) 0 off.
  Definition add:=BI_binop T_i32 (Binop_i BOI_add).
  Definition body:=[BI_get_local O;BI_get_local O;byte_at 256;BI_call O;add;
    byte_at 0;BI_tee_local O;BI_br_if O].
  Definition loop:=BI_loop (Tf [] []) body.
  Definition code:=[loop;BI_const (val 0)].
  Definition native:=@FC_func_native (eqtype.Equality.sort EchoHost.hf) inst
    (Tf [] [T_i32]) [T_i32] code.
  Lemma prepared:List.nth_error (s_funcs store) 1=Some native.
  Proof. vm_compute. reflexivity. Qed.
  Lemma memory:smem_ind store inst=Some 0%nat.
  Proof. vm_compute. reflexivity. Qed.
  Definition equal a b:=if value_eq_dec a b then true else false.
  Definition fetched k off v:=
    match List.nth_error (s_mems store) 0 with
    | None=>false
    | Some m=>
      match load_packed SX_U m (Wasm_int.N_of_uint i32m (word k)) off
          (tp_length Tp_i8) (t_length T_i32) with
      | None=>false
      | Some bs=>equal (wasm_deserialise bs T_i32) (val v) end end.
  Definition addition k z:=
    match app_binop (Binop_i BOI_add) (val k) (val z) with
    | Some v=>equal v (val (k+z))
    | _=>false end.
  Import TreeControl.
  Definition line k z:=(instruction k<?256) && (z<?128) &&
    fetched k 256 (instruction k) && addition k z &&
    fetched (k+z) 0 (next k z) &&
    Bool.eqb (equal (val (next k z)) (val 0)) (next k z=?0).
  Theorem table:forallb (fun p=>line (fst p) (snd p)) TreeWasm.pairs=true.
  Proof. vm_compute. reflexivity. Qed.
End TreeHost.
