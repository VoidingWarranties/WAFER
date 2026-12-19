(* SPDX-License-Identifier: Apache-2.0 *)
(* An actual WasmCert host. Record every call with its typed arguments.
   Echo the first argument of the requested type, or a zero of that
   type. The store, including imported memory, stays visible. *)
From Wasm Require Import datatypes operations typing opsem properties.
From Coq Require Import List NArith Bool.
Import ListNotations.
Module EchoHost.
  Definition hf:=eqtype.unit_eqType.
  Definition history:=seq.seq_eqType (seq.seq_eqType value_eqType).
  Definition calls:=list (list value).
  Definition store:=store_record (eqtype.Equality.sort hf).
  Fixpoint pick (vs:list value) t:=
    match vs with
    | []=>bitzero t
    | v::xs=>if value_type_eq_dec (typeof v) t then v else pick xs t end.
  Definition response vs t:=match t with Tf _ rs=>map (pick vs) rs end.
  Definition application (x:calls) (s:store) t (_:unit) vs y z:=
    y=vs::x /\ z=Some (s,result_values (response vs t)).
  Lemma scalar vs t:typeof (pick vs t)=t.
  Proof.
    induction vs as [|v vs IH];[now destruct t|].
    cbn [pick]. destruct (value_type_eq_dec _ _);assumption.
  Qed.
  Lemma respect vs rs:seq.all2 types_agree rs (map (pick vs) rs)=true.
  Proof.
    induction rs as [|r rs IH];[reflexivity|]. cbn [map seq.all2 types_agree].
    rewrite IH. unfold types_agree. now rewrite scalar,eqtype.eq_refl.
  Qed.
  Definition service:host hf.
  Proof.
    refine (@Build_host hf history application _ _ _).
    - intros x t s f vs y u r [_ E]. injection E as -> ->. apply store_extension_same.
    - intros x t s f vs y u r [_ E]. injection E as -> ->. trivial.
    - intros x ps rs s f vs y u r _ [_ E]. injection E as -> ->. apply respect.
  Defined.
  Theorem replies x s t vs:
    @host_application hf service x s t tt vs (vs::x) (Some (s,result_values (response vs t))).
  Proof. now split. Qed.
End EchoHost.
