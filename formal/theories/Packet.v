(* SPDX-License-Identifier: Apache-2.0 *)
(* Address frames at the actual pin interface. The peripheral learns
   neither the command nor the address from internal machine state. *)
From Sable Require Export Path.
From Coq Require Import List NArith Lia Bool.
Import ListNotations Processor Mirror Words PhysicalState Peripheral.
Module Packet.
  Local Open Scope N_scope.
  Record formed (s:file) : Prop := {
    norm : Cycle.normal s;
    state : s State = number Head;
    tag : s Header < 256;
    last : legal (field 4 3 (s Header)) = true;
    area : clip 4 (s Header) <= 10;
    instru : BusStep.fetch s = true -> s Header = 1;
    addr : s Address < 2^32;
    value : s Data < 2^64
  }.
  Definition cmd (s:file) :=
    Command (clip 4 (s Header)) (s Address) (bytes (s Header)) (BusStep.fetch s).
  Definition addr_state s a k := BusStep.stage s (number States.Addr) a (s Data) k.
  Definition start s := BusStep.stage s (number Payload) 0 (s Data) 0.
  Definition prefix s bs := Peripheral.Addr (s Header) (BusStep.fetch s) bs.
  Definition next s := if bit 7 (s Header) then Receiving (cmd s) [] else First (cmd s).
  Lemma le_cons n v : Wire.le (S n) v = (v mod 256)::Wire.le n (v/256).
  Proof.
    cbn [Wire.le]. change 255 with (N.ones 8). now rewrite N.land_ones,N.shiftr_div_pow2.
  Qed.
  Lemma low a : (a mod 256 <? 256) = true.
  Proof. apply N.ltb_lt. apply N.mod_lt;lia. Qed.
  Lemma shr a : a < 2^32 -> a/256 < 2^32.
  Proof. intro A. apply N.Div0.div_lt_upper_bound. lia. Qed.
  Section Port.
    Context {M:Type} (io:port M) (m:M) (s:file) (K:formed s).
    Local Opaque observe BusStep.accept.
    Lemma head :
      Path.moves io m Idle s 1 [] m (prefix s []) (addr_state s (s Address) 0).
    Proof.
      apply (Path.ready 0).
      - split;[exact (norm _ K)|now rewrite (state _ K)].
      - rewrite (BusStep.head_pins _ (state _ K)). unfold prefix,respond.
        rewrite (proj2 (N.ltb_lt _ _) (tag _ K)), (last _ K),
          (proj2 (N.leb_le _ _) (area _ K)).
        destruct (BusStep.fetch s) eqn:F;[rewrite (instru _ K F)|];reflexivity.
      - apply BusStep.head;[exact (norm _ K)|exact (state _ K)].
    Qed.
    Lemma address a k bs :
      a < 2^32 ->
      Path.moves io m (prefix s bs) (addr_state s a k) 1 [] m
        (let xs := bs ++ [a mod 256] in
         if Nat.eqb (length xs) 4 then
           let q:=parse (s Header) (BusStep.fetch s) xs in
           if bit 7 (s Header) then Receiving q [] else First q
         else prefix s xs)
        (if k =? 3 then BusStep.stage s (number Payload) (a/256) (s Data) 0
         else addr_state s (a/256) (clip 3 (k+1))).
    Proof.
      intro A. apply (Path.ready 0).
      - split;[apply BusStep.normal;exact (norm _ K)|reflexivity].
      - rewrite (BusStep.address_pins _ eq_refl).
        unfold respond. change (addr_state s a k Address) with a. rewrite low. unfold prefix. cbv zeta. destruct (Nat.eqb _ _);reflexivity.
      - rewrite BusStep.address;[|apply BusStep.normal;exact (norm _ K)|reflexivity|exact A].
        unfold addr_state. rewrite BusStep.nested.
        change (BusStep.stage s (number States.Addr) a (s Data) k Step) with k.
        now destruct (k =? 3).
    Qed.
    Theorem open_packet :
      Path.moves io m Idle s 5 [] m (next s) (start s).
    Proof.
      pose proof (addr _ K) as A. set (a:=s Address) in *.
      pose proof (address a 0 [] A) as B.
      pose proof (address (a/256) 1 [a mod 256] (shr _ A)) as C.
      pose proof (address (a/256/256) 2 [a mod 256;a/256 mod 256] (shr _ (shr _ A))) as D.
      pose proof (address (a/256/256/256) 3 [a mod 256;a/256 mod 256;a/256/256 mod 256]
        (shr _ (shr _ (shr _ A)))) as E.
      assert (V : [a mod 256;a/256 mod 256;a/256/256 mod 256;a/256/256/256 mod 256] = Wire.le 4 a).
      { now rewrite !le_cons. }
      assert (Z:a/256/256/256/256=0).
      { rewrite !N.Div0.div_div. apply N.div_small;exact A. }
      cbn [app length Nat.eqb] in E. rewrite Z,V in E.
      unfold parse in E. rewrite (Transactions.unpack_le 4 _ A) in E.
      exact (Path.compose head (Path.compose B (Path.compose C (Path.compose D E)))).
    Qed.
  End Port.
End Packet.
