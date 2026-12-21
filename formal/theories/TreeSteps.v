(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent semantics of each bytecode operation. Each reduction
   uses the actual store built by WasmCert instantiation. *)
From WAFER Require Export TreeHost.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
From Coq Require Import Relations.Relation_Operators.
Module TreeSteps.
  Import TreeHost TreeControl.
  Local Open Scope N_scope.
  Local Notation hf:=EchoHost.hf.
  Local Notation h:=TreeHost.service.
  Local Opaque TreeHost.store inst TreeWasm.guest word.
  Definition atom i:=@AI_basic i.
  Definition value n:=atom (BI_const (val n)).
  Definition red s f es t g ys:=@reduce hf h s store f es t store g ys.
  Definition many s f es t g ys:=
    @reduce_trans hf h (s,store,f,es) (t,store,g,ys).
  Lemma chain {s f es t g ys u d zs}:red s f es t g ys ->
    many t g ys u d zs -> many s f es u d zs.
  Proof. intros L R. unfold many. eapply rt_trans with (y:=(t,store,g,ys));[apply rt_step;exact L|exact R]. Qed.
  Lemma concat {s f es t g ys u d zs}:many s f es t g ys ->
    many t g ys u d zs -> many s f es u d zs.
  Proof. intros L R. unfold many. eapply rt_trans with (y:=(t,store,g,ys));[exact L|exact R]. Qed.
  Lemma around {n} (lh:lholed n) {s f es t g ys}:red s f es t g ys ->
    red s f (lfill lh es) t g (lfill lh ys).
  Proof. intro E. exact (r_label (lh:=lh) E eq_refl eq_refl). Qed.
  Lemma simple s f {es ys}:reduce_simple es ys -> red s f es s f ys.
  Proof. apply r_simple. Qed.
  Lemma get s k:red s (local k) [atom (BI_get_local O)] s (local k) [value k].
  Proof. apply r_get_local. reflexivity. Qed.
  Lemma put s k j:red s (local k) [value j;atom (BI_set_local O)] s (local j) [].
  Proof. exact (@r_set_local hf h (local k) (local j) O (val j) store (val j) s eq_refl eq_refl eq_refl). Qed.
  Lemma invoke s k:red s (local k) [atom (BI_call O)] s (local k) [AI_invoke O].
  Proof. exact (@r_call hf h store (local k) O O s lookup). Qed.
  Lemma mailbox s t k op z:op<256 -> z<128 -> TreeStore.move op s=Some (t,z) ->
    red s (local k) [value op;AI_invoke O] t (local k) [value z].
  Proof.
    intros O0 Z M. exact (@r_invoke_host_success hf h O _ tt [T_i32] [T_i32]
      [value op] [val op] 1 1 store store (result_values [val z]) (local k) s t
      imported eq_refl eq_refl eq_refl eq_refl eq_refl (replies s store op t z O0 Z M)).
  Qed.
  Lemma eq_val x y:TreeHost.equal x y=true <-> x=y.
  Proof. unfold TreeHost.equal. destruct (value_eq_dec _ _);split;congruence. Qed.
  Lemma byte s k i off v:fetched i off v=true ->
    red s (local k) [value i;atom (byte_at off)] s (local k) [value v].
  Proof.
    unfold fetched. destruct (List.nth_error _ _) as [m|] eqn:H;[|discriminate].
    destruct (load_packed _ _ _ _ _ _) as [bs|] eqn:L;[|discriminate].
    rewrite eq_val. intro E. unfold value. rewrite <-E.
    exact (@r_load_packed_success hf h store O (local k) T_i32 Tp_i8 (word i)
      0 off m bs SX_U s TreeHost.memory H L).
  Qed.
  Lemma sum s k z:addition k z=true ->
    red s (local k) [value k;value z;atom add] s (local k) [value (k+z)].
  Proof.
    unfold addition. destruct (app_binop _ _ _) as [v|] eqn:E;[|discriminate].
    rewrite eq_val. intro H. subst v. apply simple,rs_binop_success. exact E.
  Qed.
  Lemma tee s k v:red s (local k) [value v;atom (BI_tee_local O)]
      s (local k) [value v;value v;atom (BI_set_local O)].
  Proof. apply simple,rs_tee_local. reflexivity. Qed.
  Definition jump:=atom (BI_br_if O).
  Lemma branch s j:TreeHost.equal (val j) (val 0)=(j=?0) ->
    red s (local j) [value j;jump] s (local j) (if j=?0 then [] else [atom (BI_br O)]).
  Proof.
    destruct (N.eqb_spec j 0) as [->|N].
    - intro. apply simple,rs_br_if_false. reflexivity.
    - intro H. apply simple,rs_br_if_true. intro E.
      change (word j=word 0) in E.
      assert (K:TreeHost.equal (val j) (val 0)=true).
      { apply eq_val. unfold val. now rewrite E. } congruence.
  Qed.
End TreeSteps.
