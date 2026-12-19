(* SPDX-License-Identifier: Apache-2.0 *)
(* One instruction in its actual operand and expression context. A literal
   already is a WasmCert value. A stutter consumes one expression. The
   third outcome is embedding exhaustion, with no fabricated Wasm trap. *)
From Sable Require Export Effects.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Mirror PhysicalState Machine Retire World.
Module Progress.
  Local Open Scope N_scope.
  Module S:=StackTypes.
  Section Execution.
    Context {hf:eqtype.Equality.type} (h:host hf) (hs:eqtype.Equality.sort (host_state h)).
    Local Notation store:=(store_record (eqtype.Equality.sort hf)).
    Inductive result p (st:store) m s f base vs op es b outs : Prop :=
      | advance (st':store) out t g ws n :
          Flow.many h hs st f (Flow.code vs (op::es)) st' g (Flow.code ws es) ->
          S.types ws=outs -> (0<n)%nat ->
          path (rom p) (mut p) m s n out t ->
          at_pc (rom p) out t b base ws ->
          active p st' out t g base -> stable st st' m out s t f g base ->
          result p st m s f base vs op es b outs
      | trap status n :
          Flow.plus h hs st f (Flow.code vs (op::es)) st f [AI_trap] ->
          1<=status<=7 -> (0<n)%nat ->
          trapped (rom p) (mut p) m s n status ->
          result p st m s f base vs op es b outs
      | capacity n :
          s SP=65535 -> (0<n)%nat ->
          trapped (rom p) (mut p) m s n 9 ->
          result p st m s f base vs op es b outs.
    Definition verified a op b :=
      forall p st m s f base vs es lab ret outs,
      active p st m s f base -> at_pc (rom p) m s a base vs ->
      be_typing (environment p f lab ret) [op] (Tf (S.types vs) outs) ->
      result p st m s f base vs op es b outs.

    Lemma normal p st m s f base args rest op es b outs ws out n t :
      active p st m s f base ->
      Flow.plus h hs st f (Flow.stack args++[AI_basic op]) st f (Flow.stack ws) ->
      S.types (ws++rest)=outs -> (0<n)%nat ->
      successful (rom p) (mut p) m s base (ws++rest) n out t b ->
      scratch m out ->
      result p st m s f base (args++rest) op es b outs.
    Proof.
      intros A R W N [T [P [K I]]] D.
      destruct (active_push _ _ _ _ _ _ _ _ A K I D) as [Q G].
      exact (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         (or_intror (Flow.instruction h hs _ _ _ _ _ _ _ _ _ R)) W N T P Q G).
    Qed.
    Lemma push p st m s f base vs op es b v n a :
      active p st m s f base -> at_pc (rom p) m s a base vs ->
      Flow.many h hs st f (Flow.code vs (op::es)) st f (Flow.code (v::vs) es) ->
      StackPut.retire (rom p) (mut p) m s base vs n b v ->
      result p st m s f base vs op es b (S.types vs++[typeof v]).
    Proof.
      intros A P R Q. unfold StackPut.retire in Q.
      destruct (N.eqb_spec (base+N.of_nat (length vs)) 65535) as [E|L].
      - exact (capacity _ _ _ _ _ _ _ _ _ _ _ (n+1)%nat (eq_trans (height _ _ _ _ _ _ P) E) ltac:(lia) Q).
      - destruct Q as [t [T [J [K I]]]].
        destruct (active_push _ _ _ _ _ _ _ _ A K I (scratch_write _ _ _ _ (or_introl eq_refl)))
          as [M G].
        exact (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (n+14)%nat
          R (S.cons _ _) ltac:(lia) T J M G).
    Qed.
    Lemma update p st m s f base args rest op es b outs st' g ws out n t :
      Flow.plus h hs st f (Flow.stack args++[AI_basic op]) st' g (Flow.stack ws) ->
      S.types (ws++rest)=outs -> (0<n)%nat ->
      path (rom p) (mut p) m s n out t -> at_pc (rom p) out t b base (ws++rest) ->
      active p st' out t g base /\ stable st st' m out s t f g base ->
      result p st m s f base (args++rest) op es b outs.
    Proof.
      intros R W N T P [Q G].
      exact (advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         (or_intror (Flow.instruction h hs _ _ _ _ _ _ _ _ _ R)) W N T P Q G).
    Qed.
    Lemma fault p st m s f base args rest op es b outs status n :
      Flow.one h hs st f (Flow.stack args++[AI_basic op]) st f [AI_trap] ->
      1<=status<=7 -> (0<n)%nat -> trapped (rom p) (mut p) m s n status ->
      result p st m s f base (args++rest) op es b outs.
    Proof.
      intros R V N T. eapply trap;[|exact V|exact N|exact T]. apply Flow.fault,Flow.single. exact R.
    Qed.
    Lemma get p st m s f base vs op es b v n a :
      active p st m s f base -> at_pc (rom p) m s a base vs ->
      Flow.one h hs st f [AI_basic op] st f [Flow.lit v] ->
      StackPut.retire (rom p) (mut p) m s base vs n b v ->
      result p st m s f base vs op es b (S.types vs++[typeof v]).
    Proof.
      intros A P R Q. apply (push p st m s f base vs op es b v n a A P);[|exact Q].
      right. exact (Flow.instruction h hs st f [] op st f [v] vs es (Flow.single _ _ _ _ _ _ _ _ R)).
    Qed.
  End Execution.
End Progress.
