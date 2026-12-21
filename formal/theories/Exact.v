(* SPDX-License-Identifier: Apache-2.0 *)
(* A canonical printer used backwards. Every byte, including separators
   and escaped identifier terminators, must match the supplied stream. *)
From WAFER Require Export Format RouteName.
From Coq Require Import List String Bool ZArith.
Import ListNotations Format CellLogic.

Module Exact.
  Local Open Scope string_scope.
  Local Open Scope list_scope.
  Local Open Scope uint63_scope.
  Definition header := ascii "module " ++ ascii route_top ++ ascii " (clk,
    ena,
    rst_n,
    VPWR,
    VGND,
    ui_in,
    uio_in,
    uio_oe,
    uio_out,
    uo_out);
 input clk;
 input ena;
 input rst_n;
 inout VPWR;
 inout VGND;
 input [7:0] ui_in;
 input [7:0] uio_in;
 output [7:0] uio_oe;
 output [7:0] uio_out;
 output [7:0] uo_out;

".
  Definition regular := ascii ".VGND(VGND),
    .VNB(VGND),
    .VPB(VPWR),
    .VPWR(VPWR)".
  Definition tap := ascii ".VGND(VGND),
    .VPWR(VPWR)".
  Definition separator := ascii ",
    ".
  Definition connection pin wire := [46] ++ pin ++ [40] ++ wire ++ [41].
  Definition declaration (nm:int -> text) i := ascii " wire " ++ nm i ++ [59;10].
  Definition stmt (lib:library) (nm:int -> text) (r:row) :=
    let d := item r in
    if tag r =? 0 then
      ascii " assign " ++ nm (dest d) ++ ascii " = " ++ nm (hd 0 (args d)) ++ [59;10]
    else
      let m := PArray.get lib (tag r) in
      let ins := flat_map (fun '(pin,i) => connection pin (nm i) ++ separator)
                          (combine (inputs m) (args d)) in
      let rails := if bodypins m then regular else tap in
      let out := match output m with
                 | [] => []
                 | pin => separator ++ connection pin (nm (dest d))
                 end in
      [32] ++ cellname m ++ [32] ++ nm (name r) ++ [32;40] ++
      ins ++ rails ++ out ++ [41;59;10].
  Fixpoint collect {T} (f:int -> T) (n:nat) (i:int) xs :=
    match n with
    | O => xs
    | S n => let j := i - 1 in collect f n j (f j::xs)
    end.
  Definition range {T} (n:int) (f:int -> T) := collect f (Z.to_nat (to_Z n)) n [].
  Definition listing lib w :=
    let nm := PArray.get (names w) in
    let dec := Cut.as_list (declaration nm) (declarations w) in
    let items := rows lib w in
    let body := range (count w) (fun i => stmt lib nm (PArray.get items i)) in
    header :: dec ++ [nl] ++ body ++ [ascii "endmodule" ++ nl].

  Definition cursor := option int.
  Fixpoint scan (w:witness) (pos:cursor) (xs:text) : cursor :=
    match pos,xs with
    | None,_ => None
    | _,[] => pos
    | Some i,x::xs => if (i <? size w) && (byte (raw w) i =? x)
                      then scan w (Some (i+1)) xs else None
    end.
  Definition end_at w pos :=
    match pos with None => false | Some p => p =? size w end.
  Definition layout lib w :=
    let n := size w in
    (n <? 4294967296) && (PArray.length (raw w) =? ((n + 6) / 7)) &&
    end_at w (fold_left (scan w) (listing lib w) (Some 0)).

  Inductive spells (w:witness) : int -> text -> int -> Prop :=
    | Done i : spells w i [] i
    | More i b bs j : (i <? size w) = true -> byte (raw w) i = b ->
                        spells w (i+1) bs j -> spells w i (b::bs) j.
  Lemma scan_app w xs ys i :
    scan w i (xs ++ ys) = scan w (scan w i xs) ys.
  Proof.
    revert i. induction xs as [|x xs IH]; intros [i|]; try reflexivity; try (now destruct ys).
    cbn [List.app scan]. destruct ((i <? size w) && (byte (raw w) i =? x));
      [apply IH|now destruct ys].
  Qed.
  Lemma scan_concat w blocks i :
    fold_left (scan w) blocks i = scan w i (List.concat blocks).
  Proof.
    revert i. induction blocks as [|x xs IH]; intro i.
    - now destruct i.
    - cbn [List.concat fold_left]. rewrite IH, scan_app. reflexivity.
  Qed.
  Lemma scan_exact w xs i j :
    scan w (Some i) xs = Some j -> spells w i xs j.
  Proof.
    revert i. induction xs as [|x xs IH]; intros i H.
    - cbn [scan] in H. injection H as ->. constructor.
    - cbn [scan] in H. destruct ((i <? size w) && (byte (raw w) i =? x)) eqn:E; [|discriminate].
      apply andb_true_iff in E as [A B]. apply Uint63.eqb_spec in B.
      constructor; auto.
  Qed.
  Theorem byte_exact lib w : layout lib w = true ->
      spells w 0 (List.concat (listing lib w)) (size w).
  Proof.
    unfold layout. rewrite andb_true_iff, scan_concat. intros [_ E].
    apply scan_exact. unfold end_at in E. destruct (scan _ _ _); [|discriminate].
    now apply Uint63.eqb_spec in E; rewrite E.
  Qed.
End Exact.
