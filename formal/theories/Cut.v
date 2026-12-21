(* SPDX-License-Identifier: Apache-2.0 *)
(* Link the entire internal circuit to literals of an independently supplied
   graph. No assumptions on active inputs or reset are made at the cut. *)
From WAFER Require Export Aig Pins.
From Coq Require Import List Bool ZArith.
Import Aig Blast Processor ListNotations.

Module Cut.
  Local Open Scope uint63_scope.
  Definition last : int := 642.
  Definition code (n:nat) := of_Z (Z.of_nat n).
  Definition read base n := value base (code n).
  Definition source n := Some (code n).
  Definition state base : bank := ContextEnv.(create) (V:=R) (Pins.q (read base)).
  Definition pins base : inputs := Pins.pin (read base).
  Definition sample (b:packed_bank) :=
    flat_map (fun r => vect_to_list (ContextEnv.(getenv) b r)) registers.
  Definition edge base :=
    sample (gate_step (lower_r (state base)) (pins base)).
  Definition bounded {n} (v:vect nat n) :=
    forallb (fun k => prior last (code k)) (vect_to_list v).
  Lemma all_q r : bounded (Pins.q (fun n => n) r) = true.
  Proof. destruct r; vm_compute; reflexivity. Qed.
  Lemma all_p i : bounded (Pins.pin (fun n => n) i) = true.
  Proof. destruct i; vm_compute; reflexivity. Qed.

  Lemma input_ok rho base : agrees last rho base ->
    forall n f i, bounded (Pins.pack n f i) = true ->
    matches (represents rho) (Pins.pack n (fun j => source (f j)) i)
                             (Pins.pack n (fun j => read base (f j)) i).
  Proof.
    intro A. induction n; intros f i H; [exact I|].
    change (prior last (code (f i)) && bounded (Pins.pack n f (S i)) = true) in H.
    apply andb_true_iff in H as [B L].
    split; [apply (reads_agree _ _ _ _ A B)|apply IHn; assumption].
  Qed.
  Lemma list_ok {T} (D:T -> bool -> Prop) n (u:vect T n) v :
    matches D u v -> Forall2 D (vect_to_list u) (vect_to_list v).
  Proof.
    induction n; intros H; [constructor|].
    destruct H. constructor; [assumption|apply IHn; assumption].
  Qed.
  Definition symbolic gs := Pins.outputs source (algebra (index gs)).
  Local Opaque gate_step Combinational.result.
  Lemma interpreted rho base gs :
    Valuation.wf rho -> sat rho gs -> agrees last rho base ->
    Forall2 (represents rho) (symbolic gs) (edge base).
  Proof.
    intros W G A.
    assert (Q : forall r, observation r = false ->
      matches (represents rho) (Pins.q source r) (ContextEnv.(getenv) (state base) r)).
    { intros r _. unfold state. rewrite getenv_create.
      exact (input_ok _ _ A _ _ _ (all_q r)). }
    assert (P : forall i, matches (represents rho) (Pins.pin source i) (pins base i)).
    { intro i. exact (input_ok _ _ A _ _ _ (all_p i)). }
    pose proof (Symbolic.circuit _ _ _ _ (implements _ _ W G) _ _ Q P) as C.
    unfold symbolic, Pins.outputs, edge, sample. induction registers as [|r rs IH].
    - constructor.
    - cbn [flat_map]. apply Forall2_app; [apply list_ok,C|assumption].
  Qed.

  Fixpoint compare (us:list (option int)) (vs:list int) :=
    match us,vs with
    | [],[] => true
    | Some x :: us, y :: vs => (x =? y) && compare us vs
    | _,_ => false
    end.
  Lemma compare_ok rho us xs :
    Forall2 (represents rho) us xs ->
    forall vs, compare us vs = true -> map (value rho) vs = xs.
  Proof.
    intro H. induction H; intros [|v vs] E; try reflexivity; try discriminate.
    - now destruct x.
    - destruct x as [x|]; [|discriminate].
      cbn [compare] in E. apply andb_true_iff in E as [A B]. apply Uint63.eqb_spec in A.
      subst v. cbn [map represents] in *. now rewrite H,(IHForall2 _ B).
  Qed.
  Definition check gs vs := compare (symbolic gs) vs.
  Theorem exact_edge gs vs :
    check gs vs = true ->
    forall rho base, Valuation.wf rho -> sat rho gs -> agrees last rho base ->
      map (value rho) vs = edge base.
  Proof. intros E rho base W S A. exact (compare_ok _ _ _ (interpreted _ _ _ W S A) _ E). Qed.

  (* Packed data are proof hints. The graph and its claimed endpoint
     literals under this total decoder are the objects we check. *)
  Definition decode w := AndGate (w land 2097151)
                    ((w >> 21) land 2097151) (w >> 42).
  Fixpoint unpack {T} (f:int -> T) (a:PArray.array int) (fuel:nat) (n:int) xs :=
    match fuel with
    | O => xs
    | S k => let i := n - 1 in unpack f a k i (f (PArray.get a i)::xs)
    end.
  Definition as_list {T} (f:int -> T) (a:PArray.array int) :=
    let n := PArray.length a in unpack f a (Z.to_nat (to_Z n)) n [].
End Cut.
