(* SPDX-License-Identifier: Apache-2.0 *)
(* The two byte arrays in linear memory. The Wasm loop fetches the
   operation at 256 + pc. Its scalar result indexes the next-state
   array at pc + result. Zero as a successor terminates. *)
From WAFER Require Export TreeStore.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeControl.
  Import Sapling TreeStore.
  Local Open Scope N_scope.
  Definition entry:=2.
  Definition ret:=96.
  Definition go (op pc:N):=(op,pc,pc).
  Definition dispatch k: N*N*N:=match k:N with
    | 0=>go 128 2
    (* Decode the three bits. *)
    | 2=>(11,4,6) | 4=>(11,8,10) | 6=>(11,12,14)
    | 8=>(11,16,18) | 10=>(11,20,22) | 12=>(11,24,26) | 14=>(11,28,30)
    (* Evaluate in the current environment. *)
    | 16=>go 0 96 | 18=>go 1 96 | 20=>go 129 2 | 22=>go 130 2
    | 24=>go 131 32 | 26=>go 132 32 | 28=>go 133 32 | 30=>go 134 32
    | 32=>go 9 34 | 34=>go 4 36 | 36=>go 5 2
    (* Continuations for projections, pair, bind, call and choice. *)
    | 38=>go 7 96 | 40=>go 8 96
    | 42=>go 6 44 | 44=>go 135 2 | 46=>go 5 48 | 48=>go 10 96
    | 50=>go 5 52 | 52=>go 6 54 | 54=>go 10 56 | 56=>go 5 2
    | 58=>go 6 60 | 60=>go 136 2 | 62=>go 3 64 | 64=>go 7 52
    | 66=>(0,68,70) | 68=>go 7 2 | 70=>go 8 2
    | 96=>go 12 0
    | _=>go 255 0 end.
  Definition jump z:=match z:N with
    | 1=>38 | 2=>40 | 3=>42 | 4=>50 | 5=>58 | 6=>66 | 7=>46 | 8=>62 | _=>0 end.
  Definition instruction k:=fst (fst (dispatch k)).
  Definition next k z:=if k=?ret then jump z else
    if z=?0 then snd (fst (dispatch k)) else snd (dispatch k).
  Definition active k:=((k<=?70) && N.even k)||(k=?ret).
  Definition small k z:=if k=?ret then z<=?8 else z<=?1.
  Inductive span:N->store->N->store->Prop:=
    | last k v w z:active k=true -> move (instruction k) v=Some (w,z) -> small k z=true ->
        span k v (next k z) w
    | cat k v j u i w:j<>0 -> span k v j u -> span j u i w -> span k v i w.
  Lemma step k v w z i t:active k=true -> move (instruction k) v=Some (w,z) ->
    small k z=true -> next k z<>0 -> span (next k z) w i t -> span k v i t.
  Proof. intros E M A R H. exact (cat _ _ _ _ _ _ R (last _ _ _ _ E M A) H). Qed.
  Local Ltac tick := eapply step;[reflexivity|reflexivity|reflexivity|discriminate|].
  Local Ltac finish z := match goal with |- span ?k ?v _ ?w => exact (last k v w z eq_refl eq_refl eq_refl) end.
  Local Ltac part H := refine (cat _ _ _ _ _ _ _ (H _ _) _);[discriminate|].
  Theorem execute s p x:eval s p x ->
    forall ds rs,span entry (Store (p::s::ds) rs) ret (Store (x::ds) rs).
  Proof.
    intro E. induction E;intros ds rs.
    - do 3 tick. finish 0.
    - do 3 tick. finish 0.
    - do 4 tick. part IHE. tick. finish 0.
    - do 4 tick. part IHE. tick. finish 0.
    - do 7 tick. part IHE1. do 3 tick. part IHE2. do 2 tick. finish 0.
    - do 7 tick. part IHE1. do 5 tick. apply IHE2.
    - do 7 tick. part IHE1. do 3 tick. part IHE2. do 6 tick. apply IHE3.
    - do 7 tick. part IHE1. tick. destruct x;do 2 tick;apply IHE2.
  Qed.
  Theorem complete s p x:eval s p x ->
    span 0 (Store [p;s] []) 0 (Store [x] []).
  Proof. intro E. tick. part (execute _ _ _ E). finish 0. Qed.
End TreeControl.
