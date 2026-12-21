(* SPDX-License-Identifier: Apache-2.0 *)
(* Extraction interface. Without a catalog use the original closed
   service. With a catalog preserve typed host state for the whole run. *)
From WAFER Require Export EchoStation.
From Wasm Require Import datatypes operations.
From Coq Require Import List Bool NArith.
Import ListNotations.
Module Runner.
  Local Open Scope N_scope.
  Inductive state:=Plain (x:Station.state)|Hosted (x:EchoStation.state).
  Definition initial xs (catalog:option (N*list N)):=
    match catalog with
    | None=>Plain (Station.initial xs)
    | Some (n,ys)=>Hosted (EchoStation.initial xs n ys) end.
  Definition map3 {A B C} (f:A->state) (a:option (A*B*C)):=
    option_map (fun p=>(f (fst (fst p)),snd (fst p),snd p)) a.
  Definition map2 {A B} (f:A->state) (a:option (A*B)):=
    option_map (fun p=>(f (fst p),snd p)) a.
  Definition access s tag header fetch addr data:=match s with
    | Plain x=>map3 Plain (Station.access x tag header fetch addr data)
    | Hosted x=>map3 Hosted (EchoStation.access x tag header fetch addr data) end.
  Definition prepare s:=match s with
    | Plain x=>map2 Plain (Station.prepare x)
    | Hosted x=>map2 Hosted (EchoStation.prepare x) end.
  Definition publish s:=match s with
    | Plain x=>option_map Plain (Station.publish x)
    | Hosted x=>option_map Hosted (EchoStation.publish x) end.
  Definition invoke s k vs:=match s with
    | Plain x=>option_map Plain (Station.invoke x k vs)
    | Hosted x=>option_map Hosted (EchoStation.invoke x k vs) end.
  Definition returned s status:=match s with
    | Plain x=>map2 Plain (Station.returned x status)
    | Hosted x=>map2 Hosted (EchoStation.returned x status) end.
  Definition failure s status:=match s with
    | Plain x=>Station.failure x status|Hosted x=>EchoStation.failure x status end.
  Definition fetch s key:=match s with
    | Plain x=>GlobalRead.fetch x key|Hosted x=>EchoStation.fetch x key end.
  Inductive phase:=Boot | Start | Aborted | Active.
  Definition current s:=match s with
    | Plain (Station.Loading _ _)|Hosted (EchoStation.Loading _ _ _ _)=>Boot
    | Plain (Station.Starting _ _)|Hosted (EchoStation.Starting _ _)=>Start
    | Plain (Station.Aborted _)|Hosted (EchoStation.Aborted _ _)=>Aborted
    | _=>Active end.
  Definition render v:=
    (match typeof v with T_i32=>127|T_i64=>126|T_f32=>125|T_f64=>124 end,Linear.raw v).
  Definition history s:=match s with
    | Plain _=>[]|Hosted x=>map (map render) (rev_append (EchoStation.log x) []) end.
  Lemma faithful v w:render v=render w -> v=w.
  Proof.
    unfold render. intro E. injection E as T J.
    assert (K:typeof v=typeof w) by (destruct (typeof v),(typeof w);congruence).
    rewrite <-(EchoContract.invert v),<-(EchoContract.invert w),K,J. reflexivity.
  Qed.
End Runner.
