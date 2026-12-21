(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export Spice.
From Coq Require Import List String Bool PeanoNat.
Import ListNotations Format Spice.
Module DeviceContracts.
  Local Open Scope string_scope.
  Definition storage (c:modelled) :=
    let num a := index (names c) (ascii a) in
    let either a b := match num a with None => num b | x => x end in
    match num "a_27_47#",num "a_193_47#",either "a_466_413#" "a_475_413#",
          either "a_634_159#" "a_634_183#",num "a_891_413#",
          either "a_1059_315#" "a_1062_300#",num "Q" with
    | Some clk_n,Some clk,Some mn,Some mq,Some sq,Some sn,Some q =>
        Some (Latch.Stages clk_n clk mn mq sq sn q)
    | _,_,_,_,_,_,_ => None
    end.
  Definition check_one m c :=
    let n := network c in
    match function m with
    | CellLogic.Rising =>
        match storage c with
        | Some t => agrees (inputs m) [ascii "CLK";ascii "D"] &&
                    equal (output m) (ascii "Q") &&
                    Nat.eqb (port c) (Latch.output t) && Latch.all n t
        | None => false
        end
    | k => StaticCell.check n (List.length (inputs m)) (port c) k
    end.
  Definition temporal n t :=
    Latch.specification n t /\
    (forall x es, exists ys, Capture.trace n t x es ys) /\
    (forall d h x es ys, Capture.trace n t x (Capture.Pulse d h::es) ys ->
       Forall2 (Capture.sample n t) (d::Capture.values d es) ys).
  Definition models m c :=
    let n := network c in
    match function m with
    | CellLogic.Rising =>
      exists t, storage c = Some t /\ port c = Latch.output t /\
                agrees (inputs m) [ascii "CLK";ascii "D"] = true /\
                equal (output m) (ascii "Q") = true /\ temporal n t
    | k => StaticCell.contract n (List.length (inputs m)) (port c) k
    end.
  Theorem sound m c : check_one m c = true -> models m c.
  Proof.
    unfold check_one,models. destruct (function m); try apply StaticCell.sound.
    destruct (storage c) as [t|] eqn:T; [|discriminate].
    rewrite !andb_true_iff. intros [[[A B] E] R]. apply Nat.eqb_eq in E.
    pose proof (Latch.stages _ _ R) as S.
    exists t. split; [reflexivity|]. split; [exact E|]. split; [exact A|]. split; [exact B|].
    split; [exact S|]. split; [apply Capture.exists_trace|apply Capture.sampling; exact S].
  Qed.
  Definition check defs m :=
    match resolve defs m with Some c => check_one m c | None => false end.
  Definition validated defs m := exists c, resolve defs m = Some c /\ models m c.
  Theorem validates defs m : check defs m = true -> validated defs m.
  Proof.
    unfold check,validated. destruct (resolve defs m) as [c|]; [|discriminate].
    intro H. exists c. split; [reflexivity|now apply sound].
  Qed.
End DeviceContracts.
