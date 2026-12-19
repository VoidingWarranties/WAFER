(* SPDX-License-Identifier: Apache-2.0 *)
(* A failed callback read is meaningful only if the service retained
   the corresponding native invocation and the trap it produced.
   Ordinary port faults alone cannot supply this evidence. *)
From Sable Require Export RelayBank RelayFixed.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func contexts.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module RelayPromise.
  Import EchoHost RelayBank Peripheral.
  Local Open Scope N_scope.
  Definition valid s b:=RelayFixed.fixed s (objects b) /\
    match raised b with
    | Some x=>invoke x=Some (events b,objects b,result_trap)
    | None=>True end.
  Lemma memory s i act u:replace s i act=Some u -> RelayFixed.fixed s u.
  Proof.
    unfold replace. destruct (first _ _) as [[j m]|];[|discriminate].
    destruct (act m);[|discriminate]. injection 1 as <-. now split.
  Qed.
  Lemma variable s i j raw u:assign s i j raw=Some u -> RelayFixed.fixed s u.
  Proof.
    unfold assign. destruct (@sglob hf _ _ _) as [[[|] v]|];try discriminate.
    all:destruct (_=?_);[apply RelayFixed.global|discriminate].
  Qed.
  Lemma source g b idx base top x:decode g b idx base top=Some x -> saved x=objects b.
  Proof.
    unfold decode. destruct (nth_error _ _) as [a|];[|discriminate].
    destruct (nth_error _ _) as [f|];[|discriminate].
    destruct (@cl_type hf f) as [ts rs]. destruct (_=?_);[|discriminate].
    destruct (args _ _ _);[|discriminate]. injection 1 as <-. reflexivity.
  Qed.
  Theorem callback_ok s b g idx word u:valid s b -> callback g b idx word=Some u ->
    valid s u.
  Proof.
    intros [A _]. unfold callback.
    destruct (decode _ _ _ _ _) as [x|] eqn:X;[|discriminate].
    destruct (invoke x) as [[[y t] r]|] eqn:V;[|discriminate].
    assert (K:RelayFixed.fixed s t).
    { eapply RelayFixed.trans;[exact A|]. rewrite <-(source _ _ _ _ _ _ X).
      exact (RelayFixed.invoke _ _ _ _ _ _ _ _ V). }
    destruct r as [[|v [|z zs]]|];try discriminate;
      injection 1 as <-;split;[exact K|exact I|exact K|exact I|exact K|exact V].
  Qed.
  Lemma changed s b g q v u:valid s b -> change g b q v=Some u -> valid s u.
  Proof.
    intro H. destruct (H:valid s b) as [K D]. unfold change. cbv zeta. destruct (raised b);[discriminate|].
    destruct (region q) as [|[[[[]|[]|]|[[]|[]|]|]|[[[]|[]|]|[[]|[]|]|]|]].
    all:try (destruct (Nat.eqb _ _);[|discriminate]).
    all:try match goal with
      | |- context[Snapshot.change _ _ _ _]=>destruct (Snapshot.change _ _ _ _);[|discriminate] end.
    all:try (injection 1 as <-;exact (conj K I)).
    all:match goal with
      | |- context[expand ?s ?i ?v]=>destruct (expand s i v) as [t|] eqn:E;[|discriminate];
        injection 1 as <-;exact (conj (RelayFixed.trans _ _ _ K (memory _ _ _ _ E)) I)
      | |- context[push ?s ?i ?a ?n ?v]=>destruct (push s i a n v) as [t|] eqn:E;[|discriminate];
        injection 1 as <-;exact (conj (RelayFixed.trans _ _ _ K (memory _ _ _ _ E)) I)
      | |- context[assign ?s ?i ?j ?v]=>destruct (assign s i j v) as [t|] eqn:E;[|discriminate];
        injection 1 as <-;exact (conj (RelayFixed.trans _ _ _ K (variable _ _ _ _ _ E)) I)
      | _=>apply callback_ok;exact H end.
  Qed.
  Definition device g:=Protection.limited false (RelayBank.port g).
  Theorem invariant s g:BoundedPort.invariant (device g) (valid s).
  Proof.
    constructor.
    - intros b q u v H. cbn [device Protection.limited RelayBank.port Peripheral.read].
      destruct (Protection.allowed _ _ _);[|discriminate]. unfold RelayBank.fetch.
      destruct (raised b);[discriminate|]. cbv zeta.
      match goal with |- context[option_map _ ?x]=>destruct x;[|discriminate] end.
      injection 1 as <- _. exact H.
    - intros b q v u H. cbn [device Protection.limited RelayBank.port Peripheral.write].
      destruct (Protection.allowed _ _ _);[|discriminate]. now apply changed.
  Qed.
  Local Opaque device PhysicalState.tick PhysicalState.observe.
  Lemma frame s g fuel b l m z:Closed.run (device g) fuel b l m=Some z ->
    valid s b -> valid s (Closed.state z).
  Proof.
    revert b l m z. induction fuel as [|n IH];intros b l m z;[discriminate|].
    cbn [Closed.run]. destruct (_ && _);[discriminate|].
    destruct (respond _ _ _ _) as [[c|a c t u es]|] eqn:W;try discriminate.
    - injection 1 as <-. trivial.
    - destruct (Closed.run _ _ _ _ _) as [r|] eqn:E;[|discriminate].
      injection 1 as <-. intro H.
      exact (IH _ _ _ _ E (BoundedPort.preserves _ _ _ _ _ _ _ _ _ _ (invariant s g) H W)).
  Qed.
  Definition trapped b x:=
    @reduce_trans hf service
      (before x,saved x,empty_frame,v_to_e_list (values x)++[AI_invoke (callee x)])
      (events b,objects b,empty_frame,result_to_stack result_trap).
  Lemma failure s b x:valid s b -> raised b=Some x -> trapped b x.
  Proof. intros [_ V] E. rewrite E in V. exact (RelaySteps.executes _ _ _ _ _ _ _ _ V). Qed.
End RelayPromise.
