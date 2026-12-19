(* SPDX-License-Identifier: Apache-2.0 *)
(* The processor numbers operands from the top. WasmCert concatenates
   types from the bottom. Keep this conversion at the proof boundary. *)
From Sable Require Export Flow.
From Wasm Require Export typing typing_inversion.
From Coq Require Import List NArith Lia.
Import ListNotations.
Module StackTypes.
  Definition types vs := map typeof (rev vs).
  Lemma cons v vs : types (v::vs)=types vs++[typeof v].
  Proof. unfold types. cbn [rev]. apply map_app. Qed.
  Lemma length vs : List.length (types vs)=List.length vs.
  Proof. unfold types. now rewrite map_length,rev_length. Qed.
  Lemma app xs ys : types (xs++ys)=types ys++types xs.
  Proof. unfold types. now rewrite rev_app_distr,map_app. Qed.
  Lemma split vs pre post : types vs=pre++post ->
    exists top rest,vs=top++rest /\ types rest=pre /\ types top=post.
  Proof.
    unfold types. intro E. apply map_eq_app in E.
    destruct E as [a [b [L [P Q]]]]. exists (rev b),(rev a). rewrite !rev_involutive.
    rewrite <-rev_app_distr,<-L,rev_involutive. auto.
  Qed.
  Lemma empty vs : types vs=[] -> vs=[].
  Proof. intro E. pose proof (length vs) as L. rewrite E in L. symmetry in L. now apply length_zero_iff_nil. Qed.
  Lemma one vs pre t : types vs=pre++[t] ->
    exists v rest,vs=v::rest /\ types rest=pre /\ typeof v=t.
  Proof.
    destruct vs as [|v vs].
    - intro H. change ([]=pre++[t]) in H. symmetry in H. apply app_eq_nil in H. destruct H as [_ H]. discriminate.
    - rewrite cons. intro H. apply app_inj_tail in H. now exists v,vs.
  Qed.
  Lemma i32 vs pre : types vs=pre++[T_i32] ->
    exists v rest,vs=VAL_int32 v::rest /\ types rest=pre.
  Proof.
    intro E. destruct (one _ _ _ E) as [[v|v|v|v] [r [H [L T]]]];try discriminate. now exists v,r.
  Qed.
  Lemma two vs pre t u : types vs=pre++[t;u] ->
    exists x y rest,vs=y::x::rest /\ types rest=pre /\ typeof x=t /\ typeof y=u.
  Proof.
    replace (pre++[t;u]) with ((pre++[t])++[u]) by now rewrite <-app_assoc.
    intro E. destruct (one _ _ _ E) as [y [vs' [-> [T A]]]].
    destruct (one _ _ _ T) as [x [r [-> [F B]]]]. now exists x,y,r.
  Qed.
  Lemma top_i32 vs pre args : types vs=pre++(args++[T_i32]) ->
    exists n rest,vs=VAL_int32 n::rest /\ types rest=pre++args.
  Proof. rewrite app_assoc. apply i32. Qed.

  Lemma front C op es ins outs : be_typing C (op::es) (Tf ins outs) ->
    exists middle, be_typing C [op] (Tf ins middle) /\
                   be_typing C es (Tf middle outs).
  Proof. apply (@be_composition_typing C [op] es). Qed.
  Lemma tail C vs outs : be_typing C [] (Tf (types vs) outs) -> types vs=outs.
  Proof. apply empty_typing. Qed.
  Lemma singleton vs t : types vs=[t] -> exists v,vs=[v] /\ typeof v=t.
  Proof.
    intro H. destruct (one vs [] t H) as [v [rest [-> [R V]]]].
    now rewrite (empty _ R);exists v.
  Qed.
  Lemma lookup {A B} (f:A->B) xs i y :
    nth_error (map f xs) i=Some y -> exists x,nth_error xs i=Some x /\ f x=y.
  Proof.
    rewrite nth_error_map. destruct (nth_error xs i) as [x|];[|discriminate].
    intro H. inversion H;subst. now exists x.
  Qed.
  Lemma agree t v : typeof v=t -> types_agree t v=true.
  Proof. intros <-. destruct v;reflexivity. Qed.
  Lemma values xs : v_to_e_list xs=Flow.stack (rev xs).
  Proof. unfold Flow.stack. now rewrite rev_involutive. Qed.
End StackTypes.
