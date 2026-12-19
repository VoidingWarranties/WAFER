(* SPDX-License-Identifier: Apache-2.0 *)
(* One record-level implementation of a host call. Only a correctly
   addressed 64-bit mailbox write may produce a callback. The reply
   stays latched by function index for the subsequent read. *)
From Sable Require Export EchoWords Mailbox.
From Wasm Require Import datatypes operations.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Peripheral RamPort.
Module EchoRam.
  Local Open Scope N_scope.
  Definition log:=EchoHost.calls.
  Definition live:=(log*IndexRam.ram)%type.
  Definition model:=(log*Snapshot.store)%type.
  Definition paired (m:live) (s:model):=
    fst m=fst s /\ IndexRam.models (snd m) (snd s).
  Definition safe (rd:EchoWords.reader):=
    match rd 0 1 with
    | Some w=>(w mod 2^32<=?w/2^32) && (w/2^32<=?65536)
    | None=>false end.
  Section Program.
    Context (decode:EchoWords.codec) (types:list function_type).
    Local Notation invoke:=(EchoWords.callback decode types).
    Definition apply_to x (m:IndexRam.ram) idx fp top:=
      match invoke x (IndexRam.get m) idx fp top with
      | Some (y,b)=>if safe (IndexRam.get m) then Some (y,IndexRam.put m 10 idx b) else None
      | None=>None end.
    Definition effect (x:log) m q v:=
      if (region q=?10) && Nat.eqb (size q) 8 then
        apply_to x m (address q) (Words.field 0 16 v) (Words.field 16 16 v)
      else None.
    Definition device (rom:IndexRam.rom):=Port live
      (fun p q=>option_map (fun mv=>((fst p,fst mv),snd mv))
        (read (RamPort.device rom) (snd p) q))
      (fun p q v=>match Peripheral.write (RamPort.device rom) (snd p) q v with
        | Some m=>Some (fst p,m)
        | None=>effect (fst p) (snd p) q v end).
    Definition handler (x:log) (s:Snapshot.store) idx fp top:=
      match invoke x (Snapshot.get s) idx fp top with
      | Some (y,b)=>if safe (Snapshot.get s) then Some (y,s,b) else None
      | None=>None end.
    Lemma validity m s:IndexRam.models m s ->
      safe (IndexRam.get m)=safe (Snapshot.get s).
    Proof. intro H. unfold safe. now rewrite H. Qed.
    Lemma transaction x m s idx fp top:IndexRam.models m s ->
      both paired (apply_to x m idx fp top)
        (match handler x s idx fp top with
        | Some (y,t,b)=>Some (y,Snapshot.put t 10 idx b)
        | None=>None end).
    Proof.
      intro H. unfold apply_to,handler.
      rewrite (EchoWords.equal _ _ _ _ _ _ _ _ H),(validity _ _ H).
      destruct (invoke x (Snapshot.get s) idx fp top) as [[y b]|];[|exact I].
      destruct (safe _);[|exact I]. split;[reflexivity|now apply IndexRam.write].
    Qed.
    Definition model_io code flags:=Mailbox.external code flags handler.
    Theorem service x m s q v:IndexRam.models m s ->
      both paired (effect x m q v) (Mailbox.service handler x s q v).
    Proof.
      intro H. unfold effect,Mailbox.service.
      destruct (_ && _);[apply transaction;exact H|exact I].
    Qed.
    Theorem exact code flags:refines paired (device (IndexRam.program code flags)) (model_io code flags).
    Proof.
      pose proof (RamPort.closed code flags) as E. constructor.
      - intros [x m] [y s] q [J H]. cbn [fst] in J. subst y.
        cbn [device read model_io Mailbox.external fst snd].
        pose proof (reads _ _ _ E _ _ q H) as G.
        destruct (read (RamPort.device _) _ q) as [[t v]|],
          (read (Snapshot.closed _ _) _ q) as [[u w]|];cbn [both] in G;try contradiction;try exact I.
        exact (conj (conj eq_refl (proj1 G)) (proj2 G)).
      - intros [x m] [y s] q v [J H]. cbn [fst] in J. subst y.
        cbn [device Peripheral.write model_io Mailbox.external fst snd].
        pose proof (writes _ _ _ E _ _ q v H) as G.
        destruct (Peripheral.write (RamPort.device _) _ q v) as [t|],
          (Peripheral.write (Snapshot.closed _ _) _ q v) as [u|];cbn [both] in G;try contradiction.
        + exact (conj eq_refl G).
        + exact (service _ _ _ _ _ H).
    Qed.
  End Program.
End EchoRam.
