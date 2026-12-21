(* SPDX-License-Identifier: Apache-2.0 *)
(* Storage instructions for the Wasm evaluator. One access either
   manipulates the top few references of an immutable tree stack, or
   pushes/pops a small unsigned word on a separate return stack.
   There are no tree equality, evaluation or validator primitives. *)
From WAFER Require Export Sapling.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeStore.
  Import Sapling.
  Local Open Scope N_scope.
  Record store:=Store {data:list tree; words:list N}.
  Definition flag t:=match t with T=>0|_=>1 end.
  Definition move op v:=let d:=data v in let r:=words v in
    if op<?128 then match op,d with
    | 0,x::xs=>Some (Store xs r,flag x)
    | 1,x::_::xs=>Some (Store (x::xs) r,0)
    | 2,x::xs=>Some (Store (x::d) r,0)
    | 3,_::x::_=>Some (Store (x::d) r,0)
    | 4,_::_::x::_=>Some (Store (x::d) r,0)
    | 5,x::y::xs=>Some (Store (y::x::xs) r,0)
    | 6,x::y::z::xs=>Some (Store (y::z::x::xs) r,0)
    | 7,x::xs=>Some (Store (car x::xs) r,0)
    | 8,x::xs=>Some (Store (cdr x::xs) r,0)
    | 9,P x y::xs=>Some (Store (x::y::xs) r,0)
    | 10,x::y::xs=>Some (Store (P x y::xs) r,0)
    | 11,P x y::xs=>Some (Store (y::xs) r,flag x)
    | 12,_=>match r with
      | []=>None
      | x::rs=>Some (Store d rs,x) end
    | _,_=>None end
    else if op<?256 then Some (Store d ((op-128)::r),0) else None.
  Definition depth s:=(length (data s)+length (words s))%nat.
  Definition valid s:=Forall (fun x=>x<128) (words s).
  Lemma bounded op v w z:valid v -> move op v=Some (w,z) ->
    valid w /\ z<128 /\ (depth w<=S (depth v))%nat.
  Proof.
    destruct v as [d r]. unfold valid,move,depth. cbn [data words].
    intros V. destruct (N.ltb_spec op 128) as [L|L];[|destruct (N.ltb_spec op 256) as [U|U]];intro H.
    3:discriminate.
    2:{ injection H as <- <-. cbn [data words length]. split;[constructor;[lia|exact V]|lia]. }
    clear L. destruct op as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:repeat match goal with
      | H:context[match ?xs with nil=>_|cons _ _ =>_ end] |- _ =>destruct xs
      | H:context[match ?u with T=>_|P _ _=>_ end] |- _=>destruct u
      end;try discriminate.
    all:injection H as <- <-;cbn [data words length];try (match goal with |- context[flag ?x]=>unfold flag;destruct x end).
    all:try (inversion V;subst);repeat split;try assumption;lia.
  Qed.
End TreeStore.
