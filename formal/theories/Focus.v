(* SPDX-License-Identifier: Apache-2.0 *)
(* One active function or a saved caller, with its actual WasmCert
   frame, byte continuation, pending operands and enclosing labels. *)
From Sable Require Export Enclose History.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror Words PhysicalState Machine Retire World.
Import Display.
Module Focus.
  Local Open Scope N_scope.
  Module H:=History.
  Record point:=Point {
    fn:frame;
    returns:option value_type;
    stop:Reader.cursor;
    scopes:list mark;
    stack:list value;
    pc:Reader.cursor;
    body:list basic_instruction
  }.
  Definition height s x:=H.base s (fn x) (scopes x).
  Definition term x:=activation (fn x) (returns x) (scopes x) (Flow.code (stack x) (body x)).
  Definition insert x expr:=activation (fn x) (returns x) (scopes x)
    (Flow.surround (stack x) expr (to_e_list (body x))).
  Definition resume x vs:=Point (fn x) (returns x) (stop x) (scopes x) (vs++stack x) (pc x) (body x).
  Definition rank x := length (body x).
  Lemma inserted x vs : term (resume x vs)=insert x (Flow.stack vs).
  Proof. destruct x. unfold term,resume,insert. cbn [fn returns scopes stack body]. now rewrite Flow.resume. Qed.
  Record ready p m s x ins : Prop := {
    instance_id:f_inst (fn x)=inst p;
    past:well p (fn x) (returns x) (stop x) (scopes x);
    future:suffix p (fn x) (returns x) (stop x) (scopes x) (pc x) (body x) ins;
    stored:H.stored m s (fn x) (scopes x)
  }.
  Definition taken m s x :=
    Operands.stack m (height s x+H.len (stack x)) (stack x).
  Definition waiting p m s x r :=
    ready p m s x (S.types (stack x)++sigs r) /\ taken m s x /\
    CodePort.located (rom p) s (pc x) /\ backed s.
  Definition current p m s x :=
    ready p m s x (S.types (stack x)) /\ at_pc (rom p) m s (pc x) (height s x) (stack x).
  Definition running {U} p (st:store_record U) m s x :=
    objects p st m /\ sync s m /\ current p m s x.
  Definition lower m out (s:file) :=
    (forall j,j < s BP -> Snapshot.get out 3 j=Snapshot.get m 3 j) /\
    (forall j,j < s FP -> Snapshot.get out 2 j=Snapshot.get m 2 j).
  Lemma reflexive m s : lower m m s.
  Proof. now split. Qed.
  Lemma lower_same m out s f base : preserved m out s f base -> lower m out s.
  Proof. intros [R V]. split;intros;auto. Qed.
  Lemma limits (s t:file) m out :
    sync s m -> t Pages=s Pages -> t MaxPages=s MaxPages ->
    scratch m out -> sync t out.
  Proof. intros K P M E. apply (agrees _ _ _ _ K P M). apply E;lia. Qed.
  Lemma frame {U} p (st:store_record U) m s x :
    running p st m s x -> active p st m s (fn x) (height s x).
  Proof. intros [A [B [[I _ _ L] _]]]. constructor;[assumption..|exact (H.live _ _ _ _ L)]. Qed.
  Lemma capacity p m s x : current p m s x -> s FP<=height s x /\ height s x<=s SP.
  Proof.
    intros [_ A]. pose proof (Retire.height _ _ _ _ _ _ A). unfold height,H.base,anchor in *. lia.
  Qed.
  Lemma saved m out s t p x ins :
    ready p m s x ins -> t FP=s FP -> t BP=s BP -> t CP=s CP ->
    (forall i,i < s CP -> Snapshot.get out 3 i=Snapshot.get m 3 i) ->
    (forall i,i<height s x -> Snapshot.get out 2 i=Snapshot.get m 2 i) ->
    ready p out t x ins.
  Proof.
    intros [I W C H] F B P L V. constructor;try assumption.
    exact (H.move _ _ _ _ _ _ H F B P L V).
  Qed.
  Lemma waited m out s t p x r vs :
    waiting p m s x r -> S.types vs=sigs r ->
    t FP=s FP -> t BP=s BP -> t CP=s CP ->
    (forall i,i < s CP -> Snapshot.get out 3 i=Snapshot.get m 3 i) ->
    (forall i,i<height s x -> Snapshot.get out 2 i=Snapshot.get m 2 i) ->
    at_pc (rom p) out t (pc x) (height s x) (vs++stack x) ->
    current p out t (resume x vs).
  Proof.
    intros [A _] W F B P L V Q. unfold current,resume. cbn [stack pc].
    rewrite S.app,W. split.
    - destruct (saved _ _ _ _ _ _ _ A F B P L V). now constructor.
    - change (at_pc (rom p) out t (pc x) (H.base t (fn x) (scopes x)) (vs++stack x)).
      now rewrite (H.base_same s t (fn x) (fn x) _ F eq_refl).
  Qed.
End Focus.
