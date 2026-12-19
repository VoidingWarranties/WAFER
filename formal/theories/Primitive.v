(* SPDX-License-Identifier: Apache-2.0 *)
(* Binary productions for all 161 instructions that do not transfer
   control. Static errors such as excessive alignment stay in typing. *)
From Sable Require Export Pure Access LinearOp.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module Primitive.
  Local Open Scope N_scope.
  Module M:=MemoryPort.
  Module L:=Payload.
  Module R:=Reader.
  Inductive form :=
    | Unreachable | Nop | Drop | Select
    | Local | Assign (tee:bool) | Global | Write
    | Load (l:L.reading) | Store (w:M.writing) | Size | Grow
    | Integer (wide:bool) | Floating (wide:bool)
    | Number (x:N) (d:ArithmeticRow.row).
  Definition byte f :=
    match f with
    | Unreachable=>0 | Nop=>1 | Drop=>26 | Select=>27
    | Local=>32 | Assign tee=>VariableClock.set_op false tee | Global=>35 | Write=>36
    | Load l=>L.opcode l | Store w=>M.code w | Size=>63 | Grow=>64
    | Integer w=>Constants.int_op w | Floating w=>Constants.fp_op w
    | Number x _=>x
    end.
  Definition fixed :=
    [Unreachable;Nop;Drop;Select;Local;Assign false;Assign true;Global;Write] ++
    map Load [L.L32;L.L64;L.F32;L.F64;L.I32Byte SX_S;L.I32Byte SX_U;
      L.I32Half SX_S;L.I32Half SX_U;L.I64Byte SX_S;L.I64Byte SX_U;
      L.I64Half SX_S;L.I64Half SX_U;L.I64Word SX_S;L.I64Word SX_U] ++
    map Store [M.W32;M.W64;M.WF32;M.WF64;M.W32Byte;M.W32Half;M.W64Byte;M.W64Half;M.W64Word] ++
    [Size;Grow;Integer false;Integer true;Floating false;Floating true].
  Definition forms:=fixed++map (fun p=>Number (fst p) (snd p)) ArithmeticTable.entries.
  Definition identify x:=find (fun f=>byte f=?x) forms.
  Definition control := [2;3;4;5;11;12;13;14;15;16;17].
  Definition simple x:= Choice.admitted_byte x && negb (existsb (N.eqb x) control).
  Theorem enumeration : map byte forms=filter simple Choice.all.
  Proof. vm_compute. reflexivity. Qed.
  Theorem unique : NoDup (map byte forms).
  Proof.
    assert (K:nodup N.eq_dec (map byte forms)=map byte forms) by (vm_compute;reflexivity).
    rewrite <-K. apply NoDup_nodup.
  Qed.
  Theorem complete x : x<256 -> ((exists f,identify x=Some f) <-> simple x=true).
  Proof.
    intro X. unfold identify. split.
    - intros [f F]. apply find_some in F. destruct F as [H E]. apply N.eqb_eq in E.
      assert (L:In x (map byte forms)) by (apply in_map_iff;now exists f).
      rewrite enumeration in L. now apply filter_In in L.
    - intro S. assert (A:In x (map byte forms)).
      { rewrite enumeration. apply filter_In. now split;[apply Choice.covered|]. }
      apply in_map_iff in A. destruct A as [f [L I]].
      destruct (find _ _) as [k|] eqn:E;[now exists k|].
      apply (find_none _ _ E) in I. now rewrite L,N.eqb_refl in I.
  Qed.
  Definition checked f :=
    match f with
    | Number x d=>NumericCatalog.lookup x=Some d
    | _=>True
    end.
  Theorem sound x f : identify x=Some f -> byte f=x /\ checked f.
  Proof.
    assert (A:Forall checked forms) by
      (unfold forms;rewrite Forall_app;split;repeat (apply Forall_cons;[reflexivity|]);apply Forall_nil).
    unfold identify. intro E. apply find_some in E. destruct E as [I K].
    apply N.eqb_eq in K. split;[exact K|]. now rewrite Forall_forall in A;apply A.
  Qed.

  Import Reader.
  Definition variable (op:nat -> basic_instruction) :=
    let! j:=u32 in ret (op (N.to_nat j)).
  Definition memory (op:N->N->basic_instruction) :=
    let! al:=u32 in let! off:=u32 in ret (op al off).
  Definition reserved (op:basic_instruction) :=
    let! _:=expect 0 in ret op.
  Definition fields f : read basic_instruction :=
    match f with
    | Unreachable=>ret BI_unreachable | Nop=>ret BI_nop
    | Drop=>ret BI_drop | Select=>ret BI_select
    | Local=>variable BI_get_local | Assign tee=>variable (Access.put tee)
    | Global=>variable BI_get_global | Write=>variable BI_set_global
    | Load l=>memory (LinearOp.load_op l) | Store w=>memory (LinearOp.store_op w)
    | Size=>reserved BI_current_memory | Grow=>reserved BI_grow_memory
    | Integer w=> let! z:=leb true (WasmWord.width w) in ret (BI_const (WasmWord.pack w z))
    | Floating w=> let! bs:=many (Constants.size w) R.byte in
        ret (BI_const (Constants.floating w (Transactions.unpack bs)))
    | Number _ d=>ret (ArithmeticRow.inst d)
    end.
  Definition parse : read basic_instruction :=
    let! x:=R.byte in match identify x with Some f=>fields f | None=>R.fail end.
  Lemma var a b c x op result :
    R.byte a=Some (x,b) -> variable op b=Some (result,c) ->
    exists j,Access.immediate a x j c /\ result=op j.
  Proof.
    intros E. unfold variable,bind,ret. destruct (u32 b) as [[j d]|] eqn:U;[|discriminate].
    intro K. inversion K;subst. exists (N.to_nat j).
    split;[exists b;split;[exact E|now rewrite N2Nat.id]|reflexivity].
  Qed.
  Lemma mem a b c x op result :
    R.byte a=Some (x,b) -> memory op b=Some (result,c) ->
    exists al off,MemoryEntry.encoded a x al off c /\ result=op al off.
  Proof.
    intros E. unfold memory,bind,ret. destruct (u32 b) as [[al d]|] eqn:U;[|discriminate].
    destruct (u32 d) as [[off t]|] eqn:V;[|discriminate].
    intro K. inversion K;subst. exists al,off. split;[now exists b,d|reflexivity].
  Qed.
  Lemma zero a b c x op result :
    R.byte a=Some (x,b) -> reserved op b=Some (result,c) ->
    PageEntry.encoded a x c /\ result=op.
  Proof.
    intros E. unfold reserved,expect,bind,ret,check.
    destruct (R.byte b) as [[y d]|] eqn:U;[|discriminate].
    destruct (N.eqb_spec y 0);[subst|discriminate].
    intro K. inversion K;subst. split;[now exists b|reflexivity].
  Qed.
  Section Host.
    Context {hf:eqtype.Equality.type} (h:host hf)
      (hs:eqtype.Equality.sort (host_state h)).
    Local Notation verifies := (Progress.verified h hs).
    Theorem progress a op c : parse a=Some (op,c) -> verifies a op c.
    Proof.
      unfold parse,bind. destruct (R.byte a) as [[x b]|] eqn:E;[|discriminate].
      destruct (identify x) as [f|] eqn:K;[|discriminate].
      destruct (sound _ _ K) as [<- D]. intro U.
      destruct f;cbn [fields] in U.
      - inversion U;subst. now apply Pure.unreachable.
      - inversion U;subst. now apply Pure.nop.
      - inversion U;subst. now apply Pure.drop.
      - inversion U;subst. now apply Pure.select.
      - destruct (var _ _ _ _ _ _ E U) as [j [J ->]]. now apply Access.local.
      - destruct (var _ _ _ _ _ _ E U) as [j [J ->]]. now apply Access.assign.
      - destruct (var _ _ _ _ _ _ E U) as [j [J ->]]. now apply Access.global.
      - destruct (var _ _ _ _ _ _ E U) as [j [J ->]]. now apply Access.write.
      - destruct (mem _ _ _ _ _ _ E U) as [al [off [J ->]]]. now apply LinearOp.load.
      - destruct (mem _ _ _ _ _ _ E U) as [al [off [J ->]]]. now apply LinearOp.write.
      - destruct (zero _ _ _ _ _ _ E U) as [J ->]. now apply LinearOp.size.
      - destruct (zero _ _ _ _ _ _ E U) as [J ->]. now apply LinearOp.grow.
      - unfold bind,ret in U. destruct (leb _ _ b) as [[z d]|] eqn:V;[|discriminate].
        inversion U;subst. now apply (Pure.integer _ _ _ _ b).
      - unfold bind,ret in U. destruct (many _ _ b) as [[xs d]|] eqn:V;[|discriminate].
        inversion U;subst. now apply (Pure.float _ _ _ _ b).
      - inversion U;subst. exact (Pure.arithmetic _ _ _ _ _ _ E D).
    Qed.
  End Host.
End Primitive.
