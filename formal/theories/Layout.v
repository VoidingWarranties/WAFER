(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export Hierarchy.
From Coq Require Import List Bool.
Import ListNotations.
Module Layout.
  Local Open Scope uint63_scope.
  Definition check f g lib w vs hints :=
    match Assembly.build f g lib w vs with
    | Some s => Connectivity.check 18 0 262144 (33*Format.capacity w+32) hints s
    | None => false
    end.
  Definition matches f g lib w vs refs defs ms :=
    exists leaves main t s,
      GdsStream.scan true f = Some (leaves,Some main) /\
      GdsStream.unique leaves = true /\
      (forall c, In c leaves -> exists d,
        GdsStream.at_name (GdsStream.name c) refs = Some d /\
        GdsStream.body f c = GdsStream.body g d) /\
      NetNames.build lib w leaves vs = Some t /\
      (forall master key r v, NetNames.instance t master key = Some (r,v) ->
        forall a, Hierarchy.certified t g refs defs ms r v a) /\
      GdsElement.sequence f (Assembly.consume t) (GdsStream.content main) (Assembly.initial t)
                         (GdsStream.stop main-4) s /\
      Assembly.ready t leaves s = true /\
      Connectivity.equivalent (Assembly.scene t s).
  Local Opaque Assembly.build NetNames.build GdsStream.scan Assembly.ready.
  Theorem lvs f g lib w vs refs defs ms hints :
    GdsStream.scan false g = Some (refs,None) ->
    Forall2 (LeafSummary.represents g refs defs) ms vs ->
    check f g lib w vs hints = true ->
    matches f g lib w vs refs defs ms.
  Proof.
    intros S L. unfold check.
    destruct (Assembly.build _ _ _ _ _) as [scene|] eqn:B; [|discriminate].
    intro C. destruct (Assembly.faithful _ _ _ _ _ _ B)
      as [leaves [main [t [s [G [T [Q [H E]]]]]]]].
    destruct (GdsStream.masters _ _ _ _ G) as [rs [F [A [_ [U V]]]]].
    rewrite S in A. injection A as <-.
    exists leaves,main,t,s. split; [exact F|]. split; [exact U|].
    split; [exact V|]. split; [exact T|].
    split; [exact (Hierarchy.component _ _ _ _ _ _ _ _ _ L T)|].
    split; [exact Q|]. split; [exact H|].
    rewrite E. exact (Connectivity.sound _ _ _ _ _ _ C).
  Qed.
End Layout.
