(* SPDX-License-Identifier: Apache-2.0 *)
(* A static call dictionary. All table entries are linked in this
   instance, with duplicate types represented by a single key. *)
From WAFER Require Export Within Signatures.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import WAFER.Display.Display.
Module Links.
  Local Open Scope N_scope.
  Module G:=Signatures.
  Section Dictionary.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Record linked p (st:store) : Prop := {
      direct:forall i ps rs,nth_error (tc_func_t (declarations p)) i=Some (Tf ps rs) ->
        exists addr cl r, nth_error (inst_funcs (inst p)) i=Some addr /\
          nth_error (s_funcs st) addr=Some cl /\
          @cl_type hf cl=Tf ps rs /\ rs=sigs r;
      indirect:forall i ps rs,nth_error (tc_types_t (declarations p)) i=Some (Tf ps rs) ->
        nth_error (inst_types (inst p)) i=Some (Tf ps rs) /\ exists r,rs=sigs r;
      lookup:tc_table (declarations p)<>[] ->
        exists dict tab, NoDup dict /\ G.types (image p) dict (inst p) /\
          @G.table hf st (Build_frame [] (inst p)) (image p) dict tab
    }.
    Lemma transfer (st st':store) f g m out dict tab :
      @G.table hf st f m dict tab -> functions st st' -> f_inst g=f_inst f ->
      (forall r a,static r a -> Snapshot.get out r a=Snapshot.get m r a) ->
      @G.table hf st' g out dict tab.
    Proof.
      intros [A B C] [D E] U V. constructor.
      - now rewrite U,E.
      - intros j [addr|] X;specialize (B _ _ X);unfold G.points in *.
        + destruct B as [fn [key [cl [F [J [K [T0 H]]]]]]].
          exists fn,key,cl. rewrite U,D,V by (right;lia). auto.
        + destruct B as [k [Q R]]. exists k. now rewrite V by (right;lia).
      - destruct C as [e [K [Y M]]]. exists e. rewrite V by (left;now split). auto.
    Qed.
    Lemma unchanged p (st st':store) :
      linked p st -> functions st st' -> linked p st'.
    Proof.
      intros [A B C] E. constructor.
      - intros i ps rs K. rewrite (proj1 E). now apply A.
      - exact B.
      - intros T0. destruct (C T0) as [dict [tab [U [Y G0]]]].
        exists dict,tab. split;[exact U|]. split;[exact Y|].
        exact (transfer _ _ _ _ _ _ _ _ G0 E eq_refl (fun _ _ _=>eq_refl)).
    Qed.
    Lemma current p (st:store) m f :
      linked p st -> immutable p m -> f_inst f=inst p ->
      tc_table (declarations p)<>[] ->
      exists dict tab, NoDup dict /\ G.types m dict (f_inst f) /\
        @G.table hf st f m dict tab.
    Proof.
      intros [_ _ C] E F T0. destruct (C T0) as [dict [tab [U [Y G0]]]].
      exists dict,tab. split;[exact U|]. split.
      - rewrite F. intros j ty J. destruct (Y _ _ J) as [k [V Q]].
        exists k. rewrite E by (right;lia). auto.
      - exact (transfer _ _ _ _ _ _ _ _ G0 (conj eq_refl eq_refl) F E).
    Qed.
  End Dictionary.
End Links.
