(* SPDX-License-Identifier: Apache-2.0 *)
(* A second implementation of the FPGA equations in an independently
   bit-blastable language. Inputs are followed by the 180 latch outputs.
   Clock is port zero. A trace samples one rising edge per evaluation. *)
From WAFER Require Export BitNet GuardPort GuardBits.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Words BitNet.
Module GuardLogic.
  Local Open Scope N_scope.
  Local Infix "&&&" := conjb (at level 40,left associativity).
  Local Infix "|||" := disjb (at level 50,left associativity).
  Definition cold_n:=switch 1.
  Definition sealed:=switch 2.
  Definition prepared:=switch 3.
  Definition prepare_ok:=switch 4.
  Definition has_start:=switch 5.
  Definition launch:=switch 6.
  Definition tx:=pin 8 7.
  Definition flags:=raise 2 (pin 6 15).
  Definition req_ready:=switch 21.
  Definition req_fault:=switch 22.
  Definition resp_data:=pin 64 23.
  Definition done_q:=switch 87.
  Definition status:=pin 8 88.
  Definition header:=pin 8 96.
  Definition fetching:=switch 104.
  Definition addr:=pin 32 105.
  Definition mode:=pin 4 137.
  Definition beat:=pin 3 141.
  Definition idx:=pin 3 144.
  Definition partial:=pin 64 147.
  Definition response:=pin 56 211.

  Definition live:=cold_n &&& sealed.
  Definition running:=is mode 3 ||| is mode 7 ||| is mode 11.
  Definition active:=live &&& running.
  Definition boot_bank:=live &&& leq (lit 4 1) mode &&& leq mode (lit 4 3).
  Definition start_bank:=live &&& leq (lit 4 5) mode &&& leq mode (lit 4 7).
  Definition preparing:=live &&& is mode 4.
  Definition published:=live &&& leq (lit 4 8) mode &&& leq mode (lit 4 11).
  Definition ready:=live &&& is mode 8.
  Definition aborted:=cold_n &&& is mode 12.
  Definition valid:=pick 2 flags.
  Definition start:=pick 3 flags.
  Definition incoming:=pick 4 flags.
  Definition halt:=pick 5 flags.
  Definition trapped:=pick 6 flags.
  Definition fetch:=pick 7 flags.
  Definition head:=is beat 0.
  Definition payload:=is beat 5.
  Definition writing:=pick 7 header.
  Definition sending:=payload &&& inv writing.
  Definition last:=part 4 3 header.
  Definition tag:=keep 4 header.
  Definition len:=sum (pad 1 last) 1.
  Definition top:=plus (pad 1 addr) (pad 29 len).
  Definition no_wrap:=leq top (lit 33 (2^32)).
  Definition clear:=leq top (lit 33 Protection.low) ||| leq (lit 32 Protection.limit) addr.
  Definition wide:=is len 8.
  Definition size_ok:=is len 1 ||| is len 2 ||| is len 4 ||| wide.
  Definition permit:=
    let rd:=inv writing in
    let user:=inv boot_bank in
    chooseb (is tag 0) (chooseb writing (user &&& is len 4 &&& is addr 1)
      (wide &&& leq addr (lit 32 1))) (
    chooseb (is tag 1) (rd &&& (is len 1 ||| is len 4 ||| wide) &&& no_wrap &&&
      (user ||| leq top (lit 33 Protection.code))) (
    chooseb (is tag 2) (wide &&& less addr (lit 32 65535)) (
    chooseb (is tag 3) (wide &&& less addr (lit 32 32767)) (
    chooseb (is tag 4) (size_ok &&& no_wrap &&&
      (user ||| (leq top (lit 33 Protection.memory) &&& (rd ||| clear)))) (
    chooseb (is tag 5) (wide &&& (user ||| (less addr (lit 32 Protection.globals) &&&
      (rd ||| is addr 0)))) (
    chooseb (is tag 6) (rd &&& wide &&& (user ||| less addr (lit 32 Protection.functions))) (
    chooseb (is tag 7) (user &&& rd &&& is len 4) (
    chooseb (is tag 8) (user &&& rd &&& wide) (
    chooseb (is tag 9) (rd &&& wide &&& (user ||| less addr (lit 32 Protection.code))) (
    chooseb (is tag 10) (user &&& wide) (constant false))))))))))).
  Definition final:=equal idx last.
  Definition first:=is idx 0.
  Definition transfer:=payload &&& chooseb writing final first.
  Definition format:=same start head &&& same incoming sending &&&
    (inv fetch ||| (start &&& is tx 1)) &&& inv halt &&& inv trapped.
  Definition bad:=inv format ||| (transfer &&& inv permit).
  Definition request:=active &&& valid &&& inv bad &&& transfer.
  Definition ack:=active &&& valid &&& (inv request ||| req_ready).
  Definition error:=ack &&& (bad ||| (request &&& req_fault)).
  Definition handshake:=cat (logic error) (logic ack).
  Definition buffer:=mux first resp_data (pad 8 response).
  Definition rx:=mux (ack &&& inv error &&& sending) (keep 8 buffer) (lit 8 0).
  Definition misplaced:=(inv head &&& inv valid) ||| (halt &&& valid) |||
    (halt &&& xorb' trapped (inv (is tx 0))).
  Definition interrupted:=running &&& misplaced.
  Definition action:=
    mux ((inv (is mode 0) &&& inv sealed) ||| interrupted) (lit 3 7)
    (mux (is mode 0 &&& sealed) (lit 3 1)
    (mux (is mode 4 &&& prepared) (mux (inv prepare_ok) (lit 3 7)
      (mux has_start (lit 3 5) (lit 3 4)))
    (mux (running &&& halt) (mux trapped (lit 3 3) (lit 3 2))
    (mux (ready &&& launch) (lit 3 6) (lit 3 0))))).
  Fixpoint lookup (index:wire 7) (n:nat):wire 4:=
    match n with
    | O=>lit 4 (GuardBits.select O)
    | S k=>mux (is index (N.of_nat (S k))) (lit 4 (GuardBits.select (S k))) (lookup index k) end.
  Definition following:=lookup (cat mode action) 127.
  Definition mode_d:=mux cold_n following (lit 4 0).
  Definition done_d:=active &&& is mode 11 &&& halt &&& inv interrupted.
  Definition status_d:=mux cold_n (mux (inv (is mode 12) &&& is action 7) (lit 8 10)
    (mux (active &&& halt) tx status)) (lit 8 0).
  Definition inserted:=
    mux (is idx 0) (pad 56 tx) (
    mux (is idx 1) (pad 48 (raise 8 tx)) (
    mux (is idx 2) (pad 40 (raise 16 tx)) (
    mux (is idx 3) (pad 32 (raise 24 tx)) (
    mux (is idx 4) (pad 24 (raise 32 tx)) (
    mux (is idx 5) (pad 16 (raise 40 tx)) (
    mux (is idx 6) (pad 8 (raise 48 tx)) (raise 56 tx))))))).
  Definition assembled:=bor partial inserted.
  Definition req_data:=mux writing assembled (lit 64 0).
  Definition clear_all:=inv active ||| error ||| misplaced ||| halt.
  Definition change {n} (current fresh:wire n):=
    mux clear_all (lit n 0) (mux ack fresh current).
  Definition header_d:=change header (mux head tx header).
  Definition fetching_d:=inv clear_all &&& chooseb (ack &&& head) fetch fetching.
  Definition shifted:=cat tx (part 8 24 addr).
  Definition addr_d:=change addr (mux head (lit 32 0) (mux payload addr shifted)).
  Definition beat_d:=change beat (mux head (lit 3 1)
    (mux payload (mux final (lit 3 0) beat) (sum beat 1))).
  Definition idx_d:=change idx (mux head (lit 3 0)
    (mux payload (mux final (lit 3 0) (sum idx 1)) idx)).
  Definition partial_d:=change partial (mux head (lit 64 0)
    (mux (payload &&& writing) assembled partial)).
  Definition response_d:=change response (mux sending (part 8 56 buffer) response).
  Definition inputs:=87%nat.
  Definition state:=180%nat.
  Definition outputs:=132%nat.
  Definition d:=
    [one done_d;bus status_d;bus header_d;one fetching_d;bus addr_d;bus mode_d;
      bus beat_d;bus idx_d;bus partial_d;bus response_d].
  Definition pins:=
    [bus rx;bus handshake;one active;one boot_bank;one start_bank;one preparing;
      one published;one ready;one aborted;one done_q;bus status;one request;
      bus header;one fetching;bus addr;bus req_data].
  Definition all:=d++pins.
End GuardLogic.
