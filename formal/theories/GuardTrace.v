(* SPDX-License-Identifier: Apache-2.0 *)
(* Couple the serializer and the running processor through their pins.
   The sink supplies an arbitrary list of service opportunities with
   unconstrained values on unsampled wires. A trace may end in any beat. *)
From WAFER Require Export Serializer FailStop.
From Coq Require Import List NArith Bool Lia.
Import ListNotations Processor Mirror PhysicalState Peripheral GuardPort PacketState Serializer.
Module GuardTrace.
  Local Open Scope N_scope.
  Local Opaque observe tick rule_step Sequential.tick.
  Inductive outcome (M:Type) :=
    | Broken
    | Complete (z:Closed.result M)
    | Open (s:regs) (m:M) (clocks:nat) (events:list event).
  Arguments Broken {_}.
  Arguments Complete {_} _.
  Arguments Open {_} _ _ _ _.
  Definition push {M} es (out:outcome M):=
    match out with
    | Broken=>Broken
    | Complete z=>Complete (Closed.prefix es z)
    | Open s m n log=>Open s m (S n) (es++log)
    end.
  Definition paused boot s tx f n:=request true boot s tx f && negb (ready n).
  Definition before {M} boot s tx f n es (out:outcome M):=
    if paused boot s tx f n then out else push es out.
  Section Driver.
    Context {M:Type} (io:port M) (boot:bool).
    Local Notation dev:=(Protection.limited boot io).
    Local Notation back:=(returned io true boot).
    Local Notation post:=(updated io true boot).
    Local Notation events:=(log_of io true boot).
    Definition store s tx f m n:=state (service io true boot s tx f m n).
    Inductive wired:regs->M->list reply_pins->list (inputs*lanes)->outcome M->Prop:=
    | exhausted s m : wired s m [] [] (Open s m O [])
    | abort s m n ns tx f oe :
        interrupted s tx f=true ->
        wired s m (n::ns) [(back s tx f m n,(tx,f,oe))] Broken
    | halt_edge s m n ns tx f oe :
        interrupted s tx f=false -> halted f=true ->
        wired s m (n::ns) [(back s tx f m n,(tx,f,oe))]
          (Complete (Closed.finish (store s tx f m n) tx))
    | run_edge s m n ns tx f oe trace out :
        interrupted s tx f=false -> halted f=false ->
        wired (post s tx f m n) (store s tx f m n) ns trace out ->
        wired s m (n::ns) ((back s tx f m n,(tx,f,oe))::trace)
          (before boot s tx f n (events s tx f m n) out).
    Theorem total ns b s m : exists ps out,wired s m ns (Closed.history b ps) out.
    Proof.
      revert b s m. induction ns as [|n ns IH];intros b s m.
      - exists [],(Open s m O []). apply exhausted.
      - destruct (observe (project b)) as [[tx f] oe] eqn:W.
        destruct (interrupted s tx f) eqn:I.
        + exists [back s tx f m n],Broken. rewrite Closed.head,W. now apply abort.
        + destruct (halted f) eqn:H.
          * exists [back s tx f m n],(Complete (Closed.finish (store s tx f m n) tx)).
            rewrite Closed.head,W. now apply halt_edge.
          * destruct (IH (rule_step b (back s tx f m n)) (post s tx f m n) (store s tx f m n))
              as [ps [out C]].
            exists (back s tx f m n::ps),(before boot s tx f n (events s tx f m n) out).
            rewrite Closed.head,W. now apply run_edge.
    Qed.
    Lemma uncons s m ds p tx f oe hs out :
      wired s m ds ((p,(tx,f,oe))::hs) out ->
      exists n ns,ds=n::ns /\ p=back s tx f m n /\
       (interrupted s tx f=false ->
        if halted f then hs=[] /\ out=Complete (Closed.finish (store s tx f m n) tx)
        else exists r,wired (post s tx f m n) (store s tx f m n) ns hs r /\
          out=before boot s tx f n (events s tx f m n) r).
    Proof.
      intros C. inversion C;subst.
      - exists n,ns. split;[reflexivity|]. split;congruence.
      - exists n,ns. split;[reflexivity|]. split;[reflexivity|]. intro. match goal with F:halted _=_ |- _=>now rewrite F end.
      - exists n,ns. split;[reflexivity|]. split;[reflexivity|]. intro. match goal with F:halted _=_ |- _=>rewrite F end. eauto.
    Qed.
    Definition means m l hs out:=
      match out with
      | Broken=>False
      | Complete z=>Closed.conversation dev m l hs z
      | Open s t k log=>exists r,represents s r /\ Fragments.prefix dev m l hs k log t r
      end.
    Lemma prepend m l w b c r u es hs out :
      respond dev m l w=Some (Drive b c r u es) -> means u r hs out ->
      means m l ((Cycle.pads b c,w)::hs) (push es out).
    Proof.
      intros E. destruct out as [|z|s t k log];[auto| |].
      - intro X. exact (Closed.Accepted _ _ _ _ _ _ _ _ _ _ _ E X).
      - intros [a [V W]]. exists a. split;[exact V|]. eapply Fragments.take;[exact E|exact W].
    Qed.
    Lemma pause m l w hs out :
      enabled w=true -> means m l hs out ->
      means m l ((Closed.idle,w)::hs) out.
    Proof.
      intros V. destruct out as [|z|s t k log];[auto| |].
      - intro X. exact (Closed.Held _ _ _ _ Closed.idle _ _ V eq_refl eq_refl X).
      - intros [a [A W]]. exists a. split;[exact A|]. eapply Fragments.hold;[exact V| | |exact W];reflexivity.
    Qed.
    Lemma no_hold n s tx f : timely boot n s tx f -> paused boot s tx f n=false.
    Proof.
      unfold timely,paused. destruct (request true boot s tx f);[|reflexivity].
      intro H. now rewrite (H eq_refl).
    Qed.
    Lemma hold n s tx f : ~timely boot n s tx f -> paused boot s tx f n=true.
    Proof.
      unfold timely,paused. destruct (request true boot s tx f),(ready n);intuition congruence.
    Qed.
    Lemma finished n s tx f m x :
      agrees io boot m n s tx f (Stop x) ->
      interrupted s tx f=false /\ halted f=true /\ tx=x /\
      back s tx f m n=Closed.idle /\ store s tx f m n=m.
    Proof.
      intros [I [H [T [_ [C [R [D _]]]]]]].
      split;[exact I|]. split;[exact H|]. split;[exact T|]. split;[|exact D].
      unfold returned,sample. now rewrite C,R.
    Qed.
    Lemma driven n s tx f m b c r u es :
      agrees io boot m n s tx f (Drive b c r u es) ->
      interrupted s tx f=false /\ halted f=false /\
      back s tx f m n=Cycle.pads b c /\ store s tx f m n=u /\
      events s tx f m n=es /\ represents (post s tx f m n) r.
    Proof.
      intros [I [H [C [R [D [E A]]]]]].
      split;[exact I|]. split;[exact H|]. split;[|exact (conj D (conj E A))].
      unfold returned,sample. now rewrite C,R.
    Qed.
    Theorem refinement ps b s m l ds out :
      Restriction.productive dev m l (project b) -> represents s l ->
      wired s m ds (Closed.history b ps) out -> means m l (Closed.history b ps) out.
    Proof.
      revert b s m l ds out. induction ps as [|p ps IH];intros b s m l ds out P V C.
      { change (wired s m ds [] out) in C. inversion C;subst. exists l. split;[assumption|constructor]. }
      rewrite Closed.head in *.
      destruct (FailStop.responsive _ _ _ _ P) as [r E].
      destruct (observe (project b)) as [[tx f] oe] eqn:W.
      destruct (uncons _ _ _ _ _ _ _ _ _ C) as [n [ns [-> [J X]]]].
      destruct (decision boot n s tx f) as [A|A].
      - pose proof (Serializer.refine io boot m n s l _ _ _ _ V A E) as B.
        destruct r as [x|a c t u es].
        + destruct (finished _ _ _ _ _ _ B) as [I [H [T [R U]]]].
          specialize (X I). rewrite H in X. destruct X as [L Y].
          rewrite L,Y,U,J,R,T. rewrite T in E. now apply Closed.Finished.
        + destruct (driven _ _ _ _ _ _ _ _ _ _ B) as [I [H [R [U [D K]]]]].
          specialize (X I). rewrite H in X. destruct X as [w [G Y]].
          rewrite Y,D. unfold before. rewrite (no_hold _ _ _ _ A).
          rewrite R in J. rewrite U in G. subst p.
          eapply prepend;[exact E|]. eapply IH;[|exact K|exact G].
          rewrite <-PhysicalState.next. rewrite <-W in E. exact (Restriction.step _ _ _ _ _ _ _ _ _ P E).
      - destruct (Serializer.wait io boot m n s tx f A) as [B [I [H [S [_ [R U]]]]]].
        specialize (X I). rewrite H in X. destruct X as [w [G Y]].
        rewrite Y. unfold before. rewrite (hold _ _ _ _ A). rewrite R in J. subst p.
        apply pause;[exact B|]. unfold store in G. rewrite U,S in G.
        eapply IH;[|exact V|exact G]. pose proof (Restriction.safe _ _ _ _ P) as Z.
        rewrite W in Z. change (valid f && negb (Closed.valid (project b))=false) in Z.
        rewrite B in Z. apply negb_false_iff,Closed.active_ok in Z.
        now rewrite (proj1 (wait_hardware _ Closed.idle Z eq_refl eq_refl)).
    Qed.
    Definition guarantee m (h:Behavior.trace):=
      (forall ds,exists ps out,wired zero m ds (h ps) out) /\
      forall ds ps out,wired zero m ds (h ps) out -> means m Idle (h ps) out.
    Theorem powered c q (reset:inputs) m :
      Sequential.low_fixed c=true -> Sequential.correctness c ->
      Bits.single (reset RstN)=false ->
      Restriction.productive io m Idle PhysicalState.empty ->
      guarantee m (GateDialogue.history c (Sequential.tick c q reset)).
    Proof.
      intros G E Z P. split.
      - intros ds. destruct (total ds Sequential.cleared zero m) as [ps [out D]].
        exists ps,out. now rewrite (GateDialogue.reset _ _ _ _ G E Z).
      - intros ds ps out C. rewrite (GateDialogue.reset _ _ _ _ G E Z) in *.
        eapply refinement;[|apply initial|exact C]. rewrite GateDialogue.cold.
        exact (FailStop.progress io boot _ _ _ P).
    Qed.
    Definition turns ns:=length (filter ready ns).
    Definition useful ns (hs:list (inputs*lanes)) (out:outcome M):=match out with
      | Open _ _ k _=> length ns=length hs /\ (turns ns<=k<=length ns)%nat
      | _=>True end.
    Theorem accounting s m ns hs out : wired s m ns hs out -> useful ns hs out.
    Proof.
      intro T. induction T;try exact I.
      - now repeat split.
      - unfold before,paused. destruct out;unfold turns,useful in *;
          destruct (ready n) eqn:A;destruct (request true boot s tx f);
          cbn [negb andb push];try exact I;
          unfold turns in *;cbn [filter length];rewrite A;cbn [length];lia.
    Qed.
    Theorem enough ps b s m l ds out k z :
      Restriction.productive dev m l (project b) -> represents s l ->
      wired s m ds (Closed.history b ps) out ->
      Closed.run dev k m l (project b)=Some z -> (k<=turns ds)%nat ->
      out=Complete z.
    Proof.
      intros P R W K L. pose proof (refinement _ _ _ _ _ _ _ P R W) as V.
      destruct out as [|u|s' m' n log];[contradiction| |].
      - f_equal. exact (Closed.unique _ _ _ _ _ _ V _ _ K).
      - destruct V as [t [_ T]].
        destruct (accounting _ _ _ _ _ W) as [_ [A _]].
        destruct (Fragments.remaining _ _ _ _ _ _ _ _ _ T _ _ K)
          as [_ [[|j] [w [D [_ F]]]]];[discriminate|lia].
    Qed.
    Theorem no_deadlock c q (reset:inputs) m k z ds :
      Sequential.low_fixed c=true -> Sequential.correctness c ->
      Bits.single (reset RstN)=false ->
      Closed.run dev k m Idle PhysicalState.empty=Some z ->
      (k<=turns ds)%nat ->
      let h:=GateDialogue.history c (Sequential.tick c q reset) in
      (exists ps,wired zero m ds (h ps) (Complete z)) /\
      (forall ps out,wired zero m ds (h ps) out -> out=Complete z).
    Proof.
      intros G E Z K T h. unfold h. rewrite <-GateDialogue.cold in K.
      assert (P:Restriction.productive dev m Idle (project Sequential.cleared)).
      { intros d. left. now exists k,z. }
      split.
      - destruct (total ds Sequential.cleared zero m) as [ps [out C]].
        exists ps. rewrite (GateDialogue.reset _ _ _ _ G E Z).
        now rewrite <-(enough _ _ _ _ _ _ _ _ _ P initial C K T).
      - intros ps out C. rewrite (GateDialogue.reset _ _ _ _ G E Z) in C.
        exact (enough _ _ _ _ _ _ _ _ _ P initial C K T).
    Qed.
  End Driver.
End GuardTrace.
