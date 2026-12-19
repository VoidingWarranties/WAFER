(* SPDX-License-Identifier: Apache-2.0 *)
(* Executable specification. Rejection carries no store, so it
   cannot expose any staged allocation or segment copy. *)
From Sable Require Export Instantiate.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Module Install.
  Inductive reason := BadBytes | Invalid | Unlinked | Segment | Exhausted.
  Section Prepare.
    Context {hf:eqtype.Equality.type}.
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Inductive status :=
    | Failed (why:reason)
    | Success (src:Binary.file) (is es:list extern_t) (vs:list v_ext)
        (z:@Instantiate.result hf).
    Definition finish (s:store) d f is es :=
      let m:=Binary.ast f in
      match Catalog.link s d m is with
      | None=>Failed Unlinked
      | Some vs=>
        match Instantiate.run s m vs with
        | None=>Failed Segment
        | Some z=>Success f is es vs z end
      end.
    Definition run (s:store) d cap xs :=
      match Mvp.examine cap xs with
      | Mvp.Malformed=>Failed BadBytes
      | Mvp.Invalid _=>Failed Invalid
      | Mvp.Locals _=>Failed Exhausted
      | Mvp.Valid f is es=>finish s d f is es end.
    Definition commit (s:store) q :=
      match q with Success _ _ _ _ (s',_,_,_)=>s' | _=>s end.
    Lemma rollback (s:store) d cap xs why :
      run s d cap xs=Failed why -> commit s (run s d cap xs)=s.
    Proof. intros E. rewrite E. reflexivity. Qed.
    Context (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Definition valid cap xs f is es :=
      Binary.source xs f /\ Mvp.space cap f /\ Mvp.typing (Binary.ast f) is es.
    Definition accepted (s:store) d cap xs f is es vs z :=
      valid cap xs f is es /\ Catalog.linked s d (Binary.ast f) is vs /\
      instantiate hf h s (Binary.ast f) vs z.
    Definition rejected (s:store) d cap xs why :=
      match why with
      | BadBytes=>forall f,~Binary.source xs f
      | Invalid=>exists f,Binary.source xs f /\ Mvp.space cap f /\
          forall is es,~Mvp.typing (Binary.ast f) is es
      | Exhausted=>exists f,Binary.source xs f /\ ~Mvp.space cap f
      | Unlinked=>exists f is es,valid cap xs f is es /\
          forall vs, ~Catalog.linked s d (Binary.ast f) is vs
      | Segment=>exists f is es vs,valid cap xs f is es /\
          Catalog.linked s d (Binary.ast f) is vs /\
          forall z,~instantiate hf h s (Binary.ast f) vs z end.
    Definition spec (s:store) d cap xs q :=
      match q with
      | Success f is es vs z=>accepted s d cap xs f is es vs z
      | Failed why=>rejected s d cap xs why end.
    Lemma valid_iff cap xs f is es :
      Mvp.examine cap xs=Mvp.Valid f is es <-> valid cap xs f is es.
    Proof. apply Mvp.decides. Qed.
    Lemma sound (s:store) d cap xs : spec s d cap xs (run s d cap xs).
    Proof.
      unfold run. pose proof (Mvp.sound cap xs) as Q.
      destruct (Mvp.examine cap xs) as [|f|f|f is es].
      - exact Q.
      - now exists f.
      - now exists f.
      - unfold finish. destruct (Catalog.link _ _ _ _) as [vs|] eqn:L.
        + apply Catalog.accepts in L.
          pose proof (Instantiate.exact h hs s (Binary.ast f) vs is es) as H.
          change (valid cap xs f is es) in Q.
          destruct (Instantiate.run _ _ _) as [z|] eqn:E.
          * split;[exact Q|]. split;[exact L|].
            apply (H z (proj2 (proj2 Q)) (proj2 L)). reflexivity.
          * exists f,is,es,vs. split;[exact Q|]. split;[exact L|].
            intros z U. apply (H z (proj2 (proj2 Q)) (proj2 L)) in U. congruence.
        + exists f,is,es. split;[exact Q|]. now apply Catalog.rejects.
    Qed.
    Theorem exact (s:store) d cap xs q :
      run s d cap xs=q <-> spec s d cap xs q.
    Proof.
      split; [intro H; rewrite <-H;apply sound|].
      unfold run. destruct q as [[| | | |]|f is es vs z].
      - intro H. rewrite (proj2 (Mvp.decides cap xs Mvp.Malformed) H). reflexivity.
      - intros [f H]. rewrite (proj2 (Mvp.decides cap xs (Mvp.Invalid f)) H). reflexivity.
      - intros [f [is [es [U K]]]]. apply valid_iff in U. rewrite U.
        unfold finish. rewrite (proj2 (Catalog.rejects s d _ _) K). reflexivity.
      - intros [f [is [es [vs [U [L K]]]]]].
        rewrite (proj2 (valid_iff _ _ _ _ _) U). unfold finish.
        rewrite (proj2 (Catalog.accepts _ _ _ _ _) L).
        destruct (Instantiate.run _ _ _) as [z|] eqn:B;[|reflexivity].
        exfalso. apply (K z).
        apply (Instantiate.exact h hs s _ vs is es z (proj2 (proj2 U)) (proj2 L)). exact B.
      - intros [f H]. rewrite (proj2 (Mvp.decides cap xs (Mvp.Locals f)) H). reflexivity.
      - intros [U [L K]]. rewrite (proj2 (valid_iff _ _ _ _ _) U). unfold finish.
        rewrite (proj2 (Catalog.accepts _ _ _ _ _) L).
        rewrite (proj2 (Instantiate.exact h hs s _ vs is es z (proj2 (proj2 U)) (proj2 L)) K).
        reflexivity.
    Qed.
  End Prepare.
End Install.
