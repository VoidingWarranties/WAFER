(* SPDX-License-Identifier: Apache-2.0 *)
(* Use WasmCert's proof-carrying interpreter to check a finite native
   call in its actual shared store. Each successful step is one
   reduction, including calls into a different allocation. *)
From WAFER Require Export EchoHost Install.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func contexts interpreter_ctx.
From Coq Require Import List NArith ZArith Bool Lia Relations.Relation_Operators.
Import ListNotations.
Module RelaySteps.
  Import EchoHost.
  Local Notation cfg:=(@cfg_tuple_ctx hf).
  Local Notation store_of:=(@s_of_cfg hf).
  Local Notation code:=(@es_of_cfg hf service).
  Local Notation many:=(@reduce_trans hf service).
  Definition call_host (x:calls) (s:store) t (_:unit) vs:=
    (vs::x,Some (s,result_values (response vs t))).
  Lemma honest x s t f vs y q:call_host x s t f vs=(y,q) ->
    @host_application hf service x s t f vs y q.
  Proof. destruct f. unfold call_host. injection 1 as <- <-. exact (replies _ _ _ _). Qed.
  Definition advance:=@run_one_step_ctx hf service call_host honest.
  (* The interpreter's proof-side rewrites over equalities of empty
     sequences need not reduce in the kernel VM. Give the three trap
     rules by constructor here so that unwinding is executable. *)
  Definition unwind (s:store) (cs:list closure_ctx) (vs:list value)
    (es:list administrative_instruction):option cfg:=
    match vs,es with
    | [],[]=>match cs with
      | []=>None
      | (fc,[])::more=>Some (s,more,(FC_val fc,FC_post fc),Some AI_trap)
      | (fc,l::ls)::more=>Some (s,(fc,ls)::more,(LC_val l,LC_post l),Some AI_trap)
      end
    | _,_=>Some (s,cs,([],[]),Some AI_trap) end.
  Lemma discard x s cs vs es: (vs<>[] \/ es<>[]) ->
    @reduce_ctx hf service x x (s,cs,(vs,es),Some AI_trap) (s,cs,([],[]),Some AI_trap).
  Proof.
    intro P. unfold reduce_ctx. apply (@ctx_reduce hf service _ (list_closure_ctx_eval service));
      [reflexivity|]. apply r_simple.
    apply rs_trap with (lh:=LH_base (seq.rev vs) es);[|reflexivity].
    unfold ctx_fill at 1. simpl. unfold vs_to_es. destruct (seq.rev vs) as [|a l] eqn:V.
    - apply (f_equal (@seq.rev _)) in V. rewrite seq.revK in V. simpl in V. subst.
      injection 1 as ->. tauto.
    - destruct a;discriminate.
  Qed.
  Lemma unwind_ok x s cs vs es d:unwind s cs vs es=Some d ->
    @reduce_ctx hf service x x (s,cs,(vs,es),Some AI_trap) d.
  Proof.
    destruct vs as [|a vs],es as [|e es];cbn [unwind].
    2,3,4:injection 1 as <-;apply discard;intuition discriminate.
    destruct cs as [|[fc [|l ls]] cs];try discriminate;injection 1 as <-;
      unfold reduce_ctx.
    - destruct fc as [ws n f tail]. simpl.
      apply (@ctx_reduce hf service _ (list_closure_ctx_eval service));[reflexivity|].
      eapply r_label with (es:=[AI_local n f [AI_trap]]) (es':=[AI_trap]) (lh:=LH_base (seq.rev ws) tail);try reflexivity.
      apply r_simple,rs_local_trap.
    - apply reduce_focus_ctx;try reflexivity. destruct l as [ws n body tail]. simpl.
      apply (@ctx_reduce hf service _ (list_label_ctx_eval service));[reflexivity|].
      eapply r_label with (es:=[AI_label n body [AI_trap]]) (es':=[AI_trap]) (lh:=LH_base (seq.rev ws) tail);try reflexivity.
      apply r_simple,rs_label_trap.
  Qed.
  Definition normal x c:=match advance x c with
    | RSC_normal y t _=>Some (y,t)|_=>None end.
  Definition transition x c:=
    match c with
    | (s,cs,(vs,es),Some AI_trap)=>option_map (pair x) (unwind s cs vs es)
    | _=>normal x c end.
  Lemma normal_ok x c y t:normal x c=Some (y,t) -> @reduce_ctx hf service x y c t.
  Proof.
    unfold normal. destruct (advance x c) as [w u E| | |];try discriminate.
    injection 1 as <- <-. exact E.
  Qed.
  Lemma transition_ok x c y t:transition x c=Some (y,t) -> @reduce_ctx hf service x y c t.
  Proof.
    destruct c as [[[s cs] [vs es]] [e|]];[destruct e|];try apply normal_ok.
    cbn [transition]. destruct (unwind s cs vs es) as [d|] eqn:E;[|discriminate].
    injection 1 as <- <-. exact (unwind_ok _ _ _ _ _ _ E).
  Qed.
  Definition refresh (c:cfg):option cfg:=
    let '(s,cs,sc,o):=c in
    match ctx_update cs sc o with
    | Some (cs',sc',o')=>Some (s,cs',sc',o')
    | None=>None end.
  Theorem exact c c':refresh c=Some c' -> store_of c=store_of c' /\ code c=code c'.
  Proof.
    destruct c as [[[s cs] sc] o]. unfold refresh.
    destruct (ctx_update cs sc o) as [[[cc ss] a]|] eqn:E;[|discriminate].
    injection 1 as <-. split;[reflexivity|exact (@ctx_update_fill hf service _ _ _ _ _ _ E)].
  Qed.
  Definition finish (c:cfg):option result:=
    match c with
    | (_,[],(vs,[]),o)=>match o with
      | None=>Some (result_values (seq.rev vs))
      | Some AI_trap=>match vs with []=>Some result_trap|_=>None end
      | _=>None end
    | _=>None end.
  Lemma terminal c r:finish c=Some r -> code c=result_to_stack r.
  Proof.
    destruct c as [[[s [|k cs]] [vs es]] o];cbn [finish];try discriminate.
    destruct es;[|discriminate]. destruct o as [e|].
    - destruct e;try discriminate. destruct vs;[injection 1 as <-;reflexivity|discriminate].
    - injection 1 as <-. exact (seq.cats0 (vs_to_es vs)).
  Qed.
  Fixpoint evaluate fuel (x:calls) (c:cfg):option (calls*store*result):=
    match finish c with
    | Some r=>Some (x,store_of c,r)
    | None=>match fuel with
      | O=>None
      | S n=>match transition x c with
        | Some (y,t)=>match refresh t with Some d=>evaluate n y d|None=>None end
        | _=>None end
      end
    end.
  Definition position (x:calls) (c:cfg):=(x,store_of c,empty_frame,code c).
  Lemma step x c y t d:@reduce_ctx hf service x y c t -> refresh t=Some d ->
    @reduce_tuple hf service (position x c) (position y d).
  Proof.
    intros W E. destruct (exact _ _ E) as [P Q]. unfold position. rewrite <-P,<-Q.
    destruct c as [[[s cs] sc] o],t as [[[r cc] ss] a]. exact W.
  Qed.
  Theorem trace fuel x c y u r:evaluate fuel x c=Some (y,u,r) ->
    many (position x c) (y,u,empty_frame,result_to_stack r).
  Proof.
    revert x c. induction fuel as [|n IH];intros x c;cbn [evaluate];
      destruct (finish c) as [a|] eqn:V;try discriminate.
    1,2:injection 1 as <- <- <-;rewrite <-(terminal _ _ V);apply rt_refl.
    destruct (transition x c) as [[w t]|] eqn:F;[|discriminate].
    pose proof (transition_ok _ _ _ _ F) as E.
    destruct (refresh t) as [d|] eqn:G;[|discriminate]. intro T.
    eapply rt_trans;[apply rt_step;exact (step _ _ _ _ _ E G)|exact (IH _ _ T)].
  Qed.
  Definition initial (s:store) a (vs:list value):cfg:=
    (s,[],(seq.rev vs,[]),Some (AI_invoke a)).
  Definition invoke fuel x s a vs:=evaluate fuel x (initial s a vs).
  Theorem executes fuel x s a vs y u r:invoke fuel x s a vs=Some (y,u,r) ->
    many (x,s,empty_frame,v_to_e_list vs++[AI_invoke a])
         (y,u,empty_frame,result_to_stack r).
  Proof.
    intro T. pose proof (trace fuel x (initial s a vs) _ _ _ T) as P.
    change (many (x,s,empty_frame,vs_to_es (seq.rev vs)++[AI_invoke a])
                 (y,u,empty_frame,result_to_stack r)) in P.
    unfold vs_to_es in P. now rewrite seq.revK in P.
  Qed.
End RelaySteps.
