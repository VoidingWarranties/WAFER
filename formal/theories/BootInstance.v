(* SPDX-License-Identifier: Apache-2.0 *)
From Coq Require Import List ZArith Strings.Byte.
From Wasm Require Import datatypes operations interpreter_func instantiation_spec
  instantiation_func interp_instantiate_sound.
From WAFER Require Import Reader BootDecode BootFiles BootImage.
Import ListNotations EmptyHost Reader BootDecode.

Module BootInstance.
Definition entry_name := [Byte.x70;Byte.x72;Byte.x65;Byte.x70;Byte.x61;Byte.x72;Byte.x65].

Definition installed (x:decoded) : bool :=
  match interp_instantiate empty_store_record (ast x) [] with
  | Some ((s,i,e),None) =>
      match lookup_exported_function entry_name (tt,s,i,e) with
      | Some (_,_,_,[AI_invoke O]) => true
      | _ => false
      end
  | _ => false
  end.

Definition accepted := match run rom boot_bytes with Some x => installed x | None => false end.
Example computed : accepted = true.
Proof. vm_compute. reflexivity. Qed.

Lemma from_execution x : installed x = true ->
  exists s i e hs s' f,
  instantiate host_function_eqType host_instance empty_store_record (ast x) [] ((s,i,e),None) /\
  lookup_exported_function entry_name (tt,s,i,e) = Some (hs,s',f,[AI_invoke O]).
Proof.
  unfold installed.
  destruct (interp_instantiate empty_store_record (ast x) []) as [[[[s i] e] [k|]]|] eqn:H;
    [discriminate| |discriminate].
  destruct (lookup_exported_function entry_name (tt,s,i,e)) as [[[[h t] f] l]|] eqn:L; [|discriminate].
  destruct l as [|a l]; [discriminate|].
  destruct a; try discriminate.
  match type of L with context [AI_invoke ?k] => destruct k end; [|discriminate]. destruct l; [|discriminate].
  intros _. exists s,i,e,h,t,f. split.
  - apply interp_instantiate_imp_instantiate. exact H.
  - exact L.
Qed.

Lemma fold_invariant {A B} (p : A -> Prop) (f:A -> B -> A)
  (step : forall a b, p a -> p (f a b)) :
  forall l a, p a -> p (fold_left f l a).
Proof.
  induction l; intros; cbn; [assumption|]. apply IHl. now apply step.
Qed.

Definition preserves (s:EmptyHost.store_record) i
    (r:option (unit * EmptyHost.store_record * frame *
               list administrative_instruction)) : Prop :=
  match r with
  | None => True
  | Some (h,t,f,_) => h = tt /\ t = s /\ f = Build_frame [] i
  end.
Lemma lookup_context s i e :
  preserves s i (lookup_exported_function entry_name (tt,s,i,e)).
Proof.
  unfold lookup_exported_function. apply fold_invariant; [|exact I].
  intros [[[[h t] f] l]|] b H; [exact H|].
  repeat match goal with |- context [match ?k with _ => _ end] => destruct k end;
    cbn [preserves]; auto.
Qed.

Local Opaque run rom boot_bytes boot_descriptor BootImage.image
  interp_instantiate lookup_exported_function.
Theorem checked_boot :
  exists x types s i e,
    run rom boot_bytes = Some x /\ BootImage.image x = boot_descriptor /\
    module_typing (ast x) [] types /\
    instantiate host_function_eqType host_instance empty_store_record (ast x) [] ((s,i,e),None) /\
    lookup_exported_function entry_name (tt,s,i,e) =
        Some (tt,s,Build_frame [] i,[AI_invoke O]).
Proof.
  destruct BootImage.frozen_rom as [x [types [R [D T]]]].
  pose proof computed as C. unfold accepted in C. rewrite R in C.
  destruct (from_execution x C) as (s&i&e&h&s'&f&Inst&Look).
  pose proof (lookup_context s i e) as L.
  pose proof (eq_ind _ (preserves s i) L _ Look) as L'.
  change (h = tt /\ s' = s /\ f = Build_frame [] i) in L'.
  destruct L' as [Eh [Es Ef]]. subst h s' f.
  exists x,types,s,i,e. exact (conj R (conj D (conj T (conj Inst Look)))).
Qed.
End BootInstance.
