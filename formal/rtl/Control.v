(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Decoder.
Import ListNotations Bus.
Local Open Scope N_scope.
Local Open Scope hw_scope.

Module Labels.
  Definition target_slot := dec cp -! bits_lo 15 idx.
  Definition block_pc := pc -! lit 32 2.
  Definition branch_pc := mux (opcode 3) pc word.
  Definition record_bits :=
    lit 14 0 +++ (rd Arity &&& inv (opcode 3)) +++ opcode 3 +++ sp +++ branch_pc.
  Definition block_type :=
    either (inv (is byte 0x40 ||| between byte 0x7c 0x7f)) (trap 8)
      (both (put Arity (inv (is byte 0x40)))
        (either (opcode 4) (pop IfCond) (read Blocks block_pc 7 Targets))).
  Definition targets :=
    either (full cp) (trap 9)
      (seqp [when_ (opcode 4 &&& inv (rd Condition)) (put PC (cut 32 32 x));
             write Control (pad 17 cp) 7 record_bits Fetch; put CP (inc cp)]).
  Definition branch :=
    let depth := pad 17 (cp -! bp) in
    either (idx ==? depth) (goto Return)
      (either (cmp false cGt idx depth) (trap 8)
        (both (put CP target_slot) (read Control (pad 17 target_slot) 7 Label))).
  Definition label := seqp [
    put PC word; put SP (cut 32 16 x);
    when_ (atbit 48 x) (put CP (inc cp));
    either (atbit 49 x) (read Values (pad 16 tos) 7 Push) (goto Fetch)].
  Definition transitions : list (phase * patch) := [
    (BlockType,block_type);
    (IfCond,both (put Condition (nonzero word)) (read Blocks block_pc 7 Targets));
    (Targets,targets); (ElseLabel,both (put PC word) (goto Fetch));
    (BrIf,either (nonzero word) (goto Branch) (goto Fetch));
    (Switch,both (put Aux (mux (cmp false cLt word idx) word idx)) (goto Pick));
    (Pick,DecodeUnit.leb_start CaseIndex);
    (CaseIndex,either (is idx 0) (both (put Aux (bits_lo 32 y)) (goto Branch))
                                  (both (put Aux (dec idx)) (goto Pick)));
    (Branch,branch); (Label,label)].
End Labels.

Module Calls.
  Definition nargs := cut 32 16 x.
  Definition new_fp := mux (is cp 0) (lit 16 0) (sp -! nargs).
  Definition frame := bp +++ atbit 63 x +++ fp +++ pc.
  Definition descriptor :=
    either (full cp ||| (nonzero cp &&& cmp false cGt nargs sp)) (trap 9)
      (seqp [write Control (pad 17 cp) 7 frame Enter; put FP new_fp;
             when_ (is cp 0) (put SP nargs);
             put CP (inc cp); put BP (inc cp); put PC word;
             when_ (nonzero word) (put Aux (pad 17 (cut 48 15 x)))]).
  Definition clear_local :=
    either (is idx 0) (goto Fetch)
      (either (full sp) (trap 9)
        (seqp [write Values (pad 16 sp) 7 (lit 64 0) Clear;
               put SP (inc sp); put Aux (dec idx)])).
  Definition restore := seqp [
    put PC word; put SP fp; put FP (cut 32 16 x); put BP (cut 49 15 x);
    either (inv (atbit 48 x)) (goto Fetch)
      (either (is pc 0) (push y) (read Values (pad 16 tos) 7 Push))].
  Definition limits := seqp [
    put Pages (bits_lo 17 x); put MaxPages (cut 32 17 x);
    either (in_state Limits) (goto Call) (goto Return)].
  Definition transitions : list (phase * patch) := [
    (Init,read Boot (lit 32 0) 7 Entry);
    (Entry,both (put Aux word) (read Boot (lit 32 1) 7 Limits));
    (Limits,limits); (Refresh,limits);
    (TableSize,both (put Y x) (pop Indirect));
    (Indirect,either (cmp false cGe word (cut 32 32 y)) (trap 6) (read Table word 7 Lookup));
    (Lookup,either (full word) (trap 6)
      (seqp [put Aux word; put Y x; read Types idx 3 CheckType]));
    (CheckType,either (cut 32 32 y !=? word) (trap 7) (goto Call));
    (Call,read Funcs idx 7 Descriptor); (Descriptor,descriptor);
    (Enter,either (is pc 0) (write Host idx 7 (lit 32 0 +++ sp +++ fp) ImportCall) (goto Clear));
    (Clear,clear_local); (ImportCall,read Host idx 7 ImportValue);
    (ImportValue,seqp [put SP fp; put Y x; read Boot (lit 32 1) 7 Refresh]);
    (Return,both (put CP (dec bp)) (read Control (pad 17 (dec bp)) 7 Restore));
    (Restore,restore)].
End Calls.

Module Engine.
  Definition transitions := List.concat
    [Calls.transitions; DecodeUnit.transitions; MemoryUnit.transitions; Labels.transitions;
     [(Pad,Bus.align);(Halt,goto Halt)]].
  Definition cycle := either valid advance (dispatch (rd State) transitions (trap 8)).
  (* A concrete check catches omissions or duplicate rows. *)
  Definition covered := List.app [Head;Addr;Payload] (List.map fst transitions).
  Theorem exhaustive : forall s : phase, count_occ phase_eq_dec covered s = 1%nat.
  Proof. destruct s; vm_compute; reflexivity. Qed.
End Engine.
