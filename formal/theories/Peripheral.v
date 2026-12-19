(* SPDX-License-Identifier: Apache-2.0 *)
(* Store-facing transducer. Only the pins enter this definition. A read
   obtains one snapshot on its first payload beat. A write commits on
   its final payload beat. A rejected access acknowledges with a fault. *)
From Sable Require Export PhysicalState Wire Transactions.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Words.
Module Peripheral.
  Local Open Scope N_scope.
  Definition lanes := (N*N*N)%type.
  Record command := Command { region:N; address:N; size:nat; fetch:bool }.
  Inductive event :=
    | Read (q:command) (v:N)
    | Write (q:command) (v:N)
    | Failed (q:command).
  Record port (M:Type) := Port {
    read : M -> command -> option (M*N);
    write : M -> command -> N -> option M
  }.
  Arguments read {_} _ _ _.
  Arguments write {_} _ _ _ _.
  Inductive link :=
    | Idle
    | Addr (header:N) (fetching:bool) (prefix:list N)
    | First (q:command)
    | Sending (bytes:list N)
    | Receiving (q:command) (prefix:list N).
  Inductive reply (M:Type) :=
    | Stop (status:N)
    | Drive (data ctrl:N) (next:link) (state:M) (events:list event).
  Arguments Stop {_} _.
  Arguments Drive {_} _ _ _ _ _.
  Definition legal last := (last =? 0) || (last =? 1) || (last =? 3) || (last =? 7).
  Definition bytes h := S (N.to_nat (field 4 3 h)).
  Definition parse h flag bs := Command (clip 4 h) (Transactions.unpack bs) (bytes h) flag.
  Definition drain bs := match bs with [] => Idle | _ => Sending bs end.
  Definition enabled (w:lanes) := let '(_,io,_) := w in PhysicalState.bit 2 io.
  Section Transaction.
    Context {M:Type} (io:port M).
    Definition ack (m:M) l := Some (Drive 0 1 l m []).
    Definition failed (m:M) q := Some (Drive 0 3 Idle m [Failed q]).
    Definition begin_read m q :=
      match read io m q with
      | None => failed m q
      | Some (state,v) =>
        match Wire.le (size q) v with
        | [] => None
        | b::bs => Some (Drive b 1 (drain bs) state [Read q v])
        end
      end.
    Definition put_byte m q prefix b :=
      let bs := prefix ++ [b] in
      if Nat.eqb (length bs) (size q) then
        let v := Transactions.unpack bs in
        match write io m q v with
        | Some state => Some (Drive 0 1 Idle state [Write q v])
        | None => failed m q
        end
      else ack m (Receiving q bs).
    Definition respond m l (w:lanes) :=
      let '(b,flags,oe) := w in
      if (oe =? 252) && (b <? 256) then
        match l with
        | Idle =>
          if flags =? 0 then
            if b =? 0 then Some (Drive 0 0 Idle m []) else None
          else if flags =? 32 then
            if b =? 0 then Some (Stop 0) else None
          else if flags =? 96 then
            if b =? 0 then None else Some (Stop b)
          else if ((flags =? 12) || ((flags =? 140) && (b =? 1))) &&
                  legal (field 4 3 b) && (clip 4 b <=? 10)
               then ack m (Addr b (flags =? 140) []) else None
        | Addr h f prefix =>
          if flags =? 4 then
            let bs := prefix ++ [b] in
            if Nat.eqb (length bs) 4 then
              let q := parse h f bs in
              ack m (if PhysicalState.bit 7 h then Receiving q [] else First q)
            else ack m (Addr h f bs)
          else None
        | First q =>
          if (flags =? 20) && (b =? 0) then begin_read m q else None
        | Sending (x::xs) =>
          if (flags =? 20) && (b =? 0) then Some (Drive x 1 (drain xs) m []) else None
        | Receiving q prefix =>
          if flags =? 4 then put_byte m q prefix b else None
        | Sending [] => None
        end
      else None.
  End Transaction.
End Peripheral.
