(* SPDX-License-Identifier: Apache-2.0 *)
(* The evaluator's physical memory profile. All code and descriptor
   reads use the installed Wasm image. Only three value slots, three
   control slots and a one-use response latch are writable. *)
From WAFER Require Export TreeWasm Rapid TreePermit.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Peripheral.
Module TreeBus.
  Local Open Scope N_scope.
  Definition mailbox q:=(address q=?0) && Nat.eqb (size q) 8.
  Record slots:=Slots {x0:N;x1:N;x2:N;y0:N;y1:N;y2:N;reply:option N}.
  Definition empty:=Slots 0 0 0 0 0 0 None.
  Definition tell m z:=Slots (x0 m) (x1 m) (x2 m) (y0 m) (y1 m) (y2 m) z.
  Definition slot a x y z:option N:=match a:N with 0=>Some x|1=>Some y|2=>Some z|_=>None end.
  Definition fetch_word m q:=match region q with
    | 2=>slot (address q) (x0 m) (x1 m) (x2 m)
    | 3=>slot (address q) (y0 m) (y1 m) (y2 m)
    | 10=>if mailbox q then reply m else None
    | _=>TreeWasm.load q end.
  Definition put m q (v:N):option slots:=
    let '(Slots a b c d e f z):=m in
    match region q,address q with
    | 2,0=>Some (Slots v b c d e f z)
    | 2,1=>Some (Slots a v c d e f z)
    | 2,2=>Some (Slots a b v d e f z)
    | 3,0=>Some (Slots a b c v e f z)
    | 3,1=>Some (Slots a b c d v f z)
    | 3,2=>Some (Slots a b c d e v z)
    | _,_=>None end.
  Definition service (A:Type):=N->A->option (A*N).
  Definition probe {A} (s:slots*A) q:=
      option_map (fun z=>((if region q=?10 then tell (fst s) None else fst s,snd s),z))
        (fetch_word (fst s) q).

  Definition commit {A} (service_step:service A) (s:slots*A) q (v:N):=
    let '(m,t):=s in
      if region q=?10 then
        if mailbox q && (v=?196610) then
          match reply m with
          | Some _=>None
          | None=>option_map (fun p=>(tell m (Some (snd p)),fst p)) (service_step (x2 m) t)
          end
        else None
      else option_map (fun u=>(u,t)) (put m q v).

  Definition device {A} (service_step:service A):=Port (slots*A) probe (commit service_step).
  Definition memory:=device TreeStore.move.
  Definition model:=TreePermit.limited true memory.
  Definition once (op z:N):service bool:=fun a used=>
    if negb used && (a=?op) then Some (true,z) else None.
  Definition trial op z:=TreePermit.limited true (device (once op z)).
  Definition carry (s t:TreeStore.store) (p:slots*bool):=
    (fst p,if snd p then t else s).
  Theorem extension op s t z:TreeStore.move op s=Some (t,z) ->
    PortExtension.extends (trial op z) model (carry s t).
  Proof.
    intro M. constructor.
    - intros [m b] q w v. unfold model,memory,trial,device,carry,TreePermit.limited. cbn [read fst snd].
      unfold probe. cbn [fst snd]. destruct (TreePermit.allowed _ _ _);[|discriminate].
      destruct (fetch_word _ _);[|discriminate]. intro E. injection E as <- <-. reflexivity.
    - intros [m b] q v w. unfold model,memory,trial,device,carry,TreePermit.limited. cbn [write fst snd].
      unfold commit. destruct (TreePermit.allowed _ _ _);[|discriminate].
      destruct (region q=?10).
      + destruct (_ && _);[|discriminate]. destruct (reply m);[discriminate|].
        unfold once. destruct b;[discriminate|]. cbn [negb andb].
        destruct (N.eqb_spec (x2 m) op);[|discriminate]. intro E.
        injection E as <-. subst op. rewrite M. reflexivity.
      + destruct (put m q v);[|discriminate]. intro E. injection E as <-. reflexivity.
  Qed.
End TreeBus.
