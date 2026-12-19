(* SPDX-License-Identifier: Apache-2.0 *)
(* Total refinement for the generated loader program. The evaluator
   knows only trees. Neither acceptance nor the trace length is an
   assumption. The following equivalences quantify over arbitrary inputs. *)
From Sable Require Export TreeEmit.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith Bool Lia.
Import ListNotations.
Module TreeBoot.
  Import Sapling Vine.
  Local Open Scope N_scope.
  Definition program:=Sapling.app code_Sable_Request_Request_prepare env.
  Definition bytes:=e_list e_N.
  Definition encode:=e_prod (e_prod bytes e_N) bytes.
  Definition input xs n ys:=encode (xs,n,ys).
  Theorem runs_all xs n ys:eval (input xs n ys) program (bytes (Request.prepare (xs,n,ys))).
  Proof.
    exact (result _ _ _ _
      (use (ok_Sable_Request_Request_prepare (input xs n ys))
        (Vine.read encode (xs,n,ys) (ask (input xs n ys))))).
  Qed.
  Local Opaque program Request.prepare.
  Theorem deterministic a p v:eval a p v -> forall w,eval a p w -> w=v.
  Proof.
    intro E. induction E;intros w H;inversion H;subst;try reflexivity;
    repeat match goal with
    | IH:forall z,eval ?s ?k z->z= ?r, V:eval ?s ?k ?x |- _ =>
        specialize (IH _ V);injection IH as -> -> || subst x || idtac
    end;try reflexivity;congruence.
  Qed.
  Lemma exact xs n ys ws:eval (input xs n ys) program (bytes ws) <-> ws=Request.prepare (xs,n,ys).
  Proof.
    split;[intro H|intros ->;apply runs_all].
    exact (TreeCompare.sequence _ TreeCompare.number _ _
      (deterministic _ _ _ (runs_all xs n ys) _ H)).
  Qed.

  Local Transparent Request.prepare.
  Definition answer (p:Compact.prediction):list N:=match p with
    | Compact.Rejected r=>[Receipt.code r]
    | Compact.Prepared b _ _ us=>
      let rs:=Journal.rows b us in
      if Declarations.len rs<=?Receipt.events then
        0::Journal.start b::Journal.stream rs else [5] end.
  Lemma value xs n ys:Request.prepare (xs,n,ys)=
    match CatalogBytes.decode n ys with
    | None=>[6]
    | Some e=>answer (Compact.predict e Receipt.cap xs) end.
  Proof. unfold Request.prepare. destruct (CatalogBytes.decode n ys);reflexivity. Qed.
  Lemma invalid_wire xs n ys:eval (input xs n ys) program (bytes [6]) <->
    CatalogBytes.decode n ys=None.
  Proof.
    rewrite exact,value. destruct (CatalogBytes.decode n ys) as [e|];[|now split].
    split;[|discriminate]. unfold answer.
    destruct (Compact.predict _ _ _) as [r|];[destruct r;discriminate|].
    destruct (_<=?_);discriminate.
  Qed.
  Section Agreement.
    Context {hf:eqtype.Equality.type} (h:host hf) (state:eqtype.Equality.sort (host_state h))
      (s:store_record (eqtype.Equality.sort hf)) (d:Catalog.directory) (e:Claims.env)
      (xs:list N) (n:N) (ys:list N).
    Hypothesis C:CatalogBytes.decode n ys=Some e.
    Hypothesis K:Claims.synced s d e.
    Definition correct p:=match p with
      | Compact.Rejected r=>Install.rejected h s d Receipt.cap xs r
      | Compact.Prepared b is es us=>exists vs,
          Forall2 (Claims.refers s d e) vs us /\
          Claims.link e (Binary.ast b) is=Some us /\
          Install.accepted h s d Receipt.cap xs b is es vs
            (Instantiate.built s (Binary.ast b) vs) end.
    Lemma interpretation p:Compact.predict e Receipt.cap xs=p <-> correct p.
    Proof.
      rewrite (Compact.decides _ _ _ K). destruct p;cbn [correct Compact.exact].
      - apply (Install.exact h state).
      - split;intros [vs [R [L H]]];exists vs;split;[exact R| |exact R|];split;try exact L.
        + exact (proj1 (Install.exact h state _ _ _ _ _) H).
        + apply (Install.exact h state). exact H.
    Qed.
    Theorem all_inputs ws:
      eval (input xs n ys) program (bytes ws) <->
      exists p,correct p /\ answer p=ws.
    Proof.
      rewrite exact,value,C. split.
      - intro E. exists (Compact.predict e Receipt.cap xs). split;[now apply interpretation|congruence].
      - intros [p [H <-]]. apply interpretation in H. now rewrite H.
    Qed.
    Definition extra b us:=Receipt.events<Declarations.len (Journal.rows b us).
    Theorem rejection r:
      eval (input xs n ys) program (bytes [Receipt.code r]) <->
      Install.rejected h s d Receipt.cap xs r \/
      (r=Install.Exhausted /\ exists b is es us,correct (Compact.Prepared b is es us) /\ extra b us).
    Proof.
      rewrite all_inputs. split.
      - intros [[why|b is es us] [H W]].
        + assert (why=r) by (destruct r,why;try reflexivity;discriminate). subst. now left.
        + unfold answer in W. destruct (N.leb_spec (Declarations.len (Journal.rows b us)) Receipt.events);
            [discriminate|]. right. split;[destruct r;try reflexivity;discriminate|].
          exists b,is,es,us. now split.
      - intros [R|[-> [b [is [es [us [T E]]]]]]].
        + exists (Compact.Rejected r). now split.
        + exists (Compact.Prepared b is es us). split;[exact T|]. unfold answer.
          unfold extra in E. rewrite (proj2 (N.leb_gt _ _) E). reflexivity.
    Qed.
    Theorem acceptance rest:
      eval (input xs n ys) program (bytes (0::rest)) <->
      exists b is es us,correct (Compact.Prepared b is es us) /\
        Declarations.len (Journal.rows b us)<=Receipt.events /\
        rest=Journal.start b::Journal.stream (Journal.rows b us).
    Proof.
      rewrite all_inputs. split.
      - intros [[why|b is es us] [H W]];[destruct why;discriminate|]. unfold answer in W.
        destruct (N.leb_spec (Declarations.len (Journal.rows b us)) Receipt.events);
          [|discriminate]. injection W as <-. exists b,is,es,us. auto.
      - intros [b [is [es [us [H [G ->]]]]]].
        exists (Compact.Prepared b is es us). split;[exact H|].
        unfold answer. now rewrite (proj2 (N.leb_le _ _) G).
    Qed.
  End Agreement.
End TreeBoot.
