(* SPDX-License-Identifier: Apache-2.0 *)
(* Read a sample at each labelled metal pad, allowing every contact
   interpretation certified by the layout proof. No D wire or saved
   state is exposed to the external store. *)
From WAFER Require Export SwitchMacro GateDialogue.
From Coq Require Import List Bool ZArith Uint63.
Import ListNotations CellLogic Connectivity.
Module PadSample.
  Import RouteScene SwitchMacro.
  Local Open Scope uint63_scope.
  Local Opaque PowerModel.circuit Powered.codes.
  Definition voltage b R v i bit:=exists p,pin b i p /\
    Potential.has (metal b) R v (terminal_pad b p) bit.
  Definition rails b R v:=voltage b R v 0 false /\ voltage b R v 1 true.
  Definition input b R p v:=
    rails b R v /\ voltage b R v 2 false /\
    forall d,In d Powered.inputs ->
      voltage b R v (dest d) (SignalTrace.sensor Boundary.zero p (slot d)).
  Definition unpack xs:=(GateDialogue.byte xs,GateDialogue.byte (skipn 8 xs),
                           GateDialogue.byte (skipn 16 xs)).
  Definition output b R v result:=
    exists bits,Forall2 (voltage b R v) Powered.outputs bits /\ unpack bits=result.
  Definition bus b v:=unpack (map (net b v) Powered.outputs).
  Lemma bounds:forallb (fun d=>(dest d <? 45) &&
     match behavior d with Rising=>true|_=>false end) Powered.inputs=true /\
     forallb (fun i=>i <? 45) Powered.outputs=true.
  Proof. split;vm_compute;reflexivity. Qed.
  Section Metal.
    Context (b:floor) (B:RouteScene.read b) (R:Contact.piece->Contact.piece->Prop) (H:interpretation R).
    Theorem at_pad v i bit:(i <? 45)=true ->
      (voltage b R v i bit <-> net b v i=bit).
    Proof.
      intro L. split.
      - intros [p [[_ [_ [[X [I E]] _]]] A]].
        exact (Potential.unique _ R v (graph _ B) H _ _ _
          (Potential.wire _ R v (graph _ B) H _ _ _ (directory _ B) X I E) A).
      - intro E. destruct (pads _ B i L) as [p P]. exists p. split;[exact P|].
        destruct P as [_ [_ [[X [I T]] _]]]. rewrite <-E.
        exact (Potential.wire _ R v (graph _ B) H _ _ _ (directory _ B) X I T).
    Qed.
    Theorem driving p v:SignalTrace.boundary p (net b v) -> input b R p v.
    Proof.
      intros [[G C] A]. split.
      - split;[exact (proj2 (at_pad v 0 false eq_refl) G)|].
        apply (proj2 (at_pad v 1 true eq_refl)).
        exact (proj1 (Forall_forall _ _) A (Powered.fixed 1 0) (or_introl eq_refl)).
      - split;[exact (proj2 (at_pad v 2 false eq_refl) C)|].
        intros d I. pose proof (proj1 (forallb_forall _ _) (proj1 bounds) d I) as T.
        cbv beta in T. apply andb_true_iff in T as [L T]. apply (proj2 (at_pad _ _ _ L)).
        pose proof (proj1 (Forall_forall _ _) A _ I) as D.
        unfold SignalOrder.satisfies in D. destruct (behavior d);[discriminate T|discriminate T|exact D|discriminate T].
    Qed.
    Lemma many {T U:Set} (V:T->U->Prop) (f:T->U) xs:
      (forall x y,In x xs -> (V x y <-> f x=y)) ->
      forall ys,Forall2 V xs ys <-> map f xs=ys.
    Proof.
      intros D ys. split.
      - intro A. induction A as [|x y xs ys X _ IH];[reflexivity|].
        cbn [map]. f_equal.
        + exact (proj1 (D x y (or_introl eq_refl)) X).
        + exact (IH (fun a c I=>D a c (or_intror I))).
      - intros <-. induction xs as [|x xs IH];constructor.
        + exact (proj2 (D x _ (or_introl eq_refl)) eq_refl).
        + exact (IH (fun a c I=>D a c (or_intror I))).
    Qed.
    Lemma pack v result:output b R v result <-> bus b v=result.
    Proof.
      assert (T:forall bs,Forall2 (voltage b R v) Powered.outputs bs <->
        map (net b v) Powered.outputs=bs).
      { apply many. intros i y D.
        exact (at_pad v i y (proj1 (forallb_forall _ _) (proj2 bounds) _ D)). }
      split.
      - intros [bs [A E]]. unfold bus. rewrite (proj1 (T _) A). exact E.
      - intro E. exists (map (net b v) Powered.outputs). exact (conj (proj2 (T _) eq_refl) E).
    Qed.
    Theorem receive vs results:
      Forall2 (output b R) vs results <-> map (bus b) vs=results.
    Proof. apply many. intros v y _. exact (pack v y). Qed.
    Theorem feed ps vs:SignalTrace.drives ps (signals b vs) -> Forall2 (input b R) ps vs.
    Proof.
      revert ps. induction vs as [|v vs IH];intros ps P;unfold signals in P;cbn [map] in P.
      - inversion P. constructor.
      - inversion P;subst. constructor;[now apply driving|now apply IH].
    Qed.
  End Metal.
  Lemma tail (xs ys:list bool):length xs=623%nat -> skipn 623 (xs++ys)=ys.
  Proof. intro E. rewrite <-E. apply GateDialogue.skip. Qed.
  Lemma reply b v:
    GateDialogue.decode (map (net b v) (Powered.endpoints PowerModel.circuit))=bus b v.
  Proof.
    unfold Powered.endpoints,GateDialogue.decode. rewrite map_app,tail.
    - reflexivity.
    - rewrite !map_length. exact Sequential.count_codes.
  Qed.
  Theorem observe b q ps vs hs:RouteScene.read b ->
    trace b q ps vs hs -> map (bus b) vs=map GateDialogue.decode
        (Sequential.stream PowerModel.circuit q ps).
  Proof.
    intros B T. rewrite <-(samples b B _ _ _ _ T).
    unfold SignalTrace.samples,signals. rewrite !map_map.
    symmetry. apply map_ext. intro v. exact (reply b v).
  Qed.
End PadSample.
