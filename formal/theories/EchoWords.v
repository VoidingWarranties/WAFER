(* SPDX-License-Identifier: Apache-2.0 *)
(* The callback indices come from the bus. A signature and an argument
   window are checked before recording a host observation. *)
From WAFER Require Export EchoHost RamPort Linear.
From Wasm Require Import datatypes operations.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module EchoWords.
  Local Open Scope N_scope.
  Definition reader:=N->N->option N.
  Definition codec:=value_type->N->value.
  Fixpoint values (decode:codec) (rd:reader) base ts :=
    match ts with
    | []=>Some []
    | t::ts=>
      match rd 2 base with
      | Some raw=>
        let v:=decode t raw in
        if Linear.raw v=?raw then option_map (cons v) (values decode rd (base+1) ts)
        else None
      | None=>None end end.
  Definition reply vs rs:=match rs with
    | []=>Some 0
    | [t]=>Some (Linear.raw (EchoHost.pick vs t))
    | _=>None end.
  Definition callback decode types (x:EchoHost.calls) rd idx fp top:=
    match nth_error types (N.to_nat idx) with
    | Some (Tf ps rs)=>
      if fp+N.of_nat (length ps)=?top then
        match values decode rd fp ps with
        | Some vs=>option_map (fun z=>(vs::x,z)) (reply vs rs)
        | None=>None end
      else None
    | None=>None end.
  Definition inputs (rd:reader) base vs:=
    forall j v,nth_error vs j=Some v -> rd 2 (base+N.of_nat j)=Some (Linear.raw v).
  Lemma decoded decode rd base vs:
    (forall v,decode (typeof v) (Linear.raw v)=v) -> inputs rd base vs ->
    values decode rd base (map typeof vs)=Some vs.
  Proof.
    intro H. revert base. induction vs as [|v vs IH];intros base A;[reflexivity|].
    cbn [map values].
    pose proof (A O v eq_refl) as J. rewrite N.add_0_r in J.
    rewrite J,H,N.eqb_refl,IH;[reflexivity|].
    intros j x E. replace (base+1+N.of_nat j) with (base+N.of_nat (S j)) by lia.
    exact (A (S j) x E).
  Qed.
  Lemma same decode ts base (s t:reader):(forall r a,s r a=t r a) ->
    values decode s base ts=values decode t base ts.
  Proof.
    intro V. revert base. induction ts;intro base;[reflexivity|].
    cbn [values]. now rewrite V,IHts.
  Qed.
  Theorem equal decode types x m s idx fp top:IndexRam.models m s ->
    callback decode types x (IndexRam.get m) idx fp top=
    callback decode types x (Snapshot.get s) idx fp top.
  Proof.
    intro H. unfold callback. destruct (nth_error _ _) as [[ps rs]|];[|reflexivity].
    now rewrite (same _ _ _ _ _ H).
  Qed.
  Theorem answers decode types x rd idx fp vs rs:
    (forall v,decode (typeof v) (Linear.raw v)=v) ->
    nth_error types (N.to_nat idx)=Some (Tf (map typeof vs) rs) ->
    inputs rd fp vs ->
    callback decode types x rd idx fp (fp+N.of_nat (length vs))=
    option_map (fun z=>(vs::x,z)) (reply vs rs).
  Proof.
    intros V T I. unfold callback. now rewrite T,map_length,N.eqb_refl,(decoded _ _ _ _ V I).
  Qed.
End EchoWords.
