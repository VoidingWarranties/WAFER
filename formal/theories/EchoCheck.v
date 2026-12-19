(* SPDX-License-Identifier: Apache-2.0 *)
(* A hosted transcript records the exact type and raw bits of every
   callback argument as well as entry, elapsed clocks and return value. *)
From Sable Require Export EchoProof Runner.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module EchoCheck.
  Local Open Scope N_scope.
  Local Opaque Rapid.run QuickLogic.update EchoGuest.device Compact.predict
    EchoGuest.reset EchoGuest.prepare.
  Definition event:=list (N*N).
  Definition events (x:EchoRam.log):=map (map Runner.render) (rev_append x []).
  Record observation:=Seen {input:EchoChoice.command;clocks:N;status:N;bits:option N;calls:list event}.
  Definition output (t:EchoGuest.turn):=
    let a:=fst t in let z:=snd t in let c:=Closed.status z in
    Seen (EchoChoice.key a) (N.of_nat (Closed.clocks z)) c
      (if c=?0 then match Session.result a with
         | None=>None|Some _=>Some (Snapshot.data (snd (Closed.state z)) 2 0) end
       else None) (events (fst (Closed.state z))).
  Definition pair_dec(x y:N*N):{x=y}+{x<>y}.
  Proof. decide equality;apply N.eq_dec. Defined.
  Definition agree (x y:list event):=if list_eq_dec (list_eq_dec pair_dec) x y then true else false.
  Lemma exact_log x y:agree x y=true <-> x=y.
  Proof. unfold agree. destruct (list_eq_dec (list_eq_dec pair_dec) x y);split;congruence. Qed.
  Definition same a b:=match a,b with
    | None,None=>true|Some x,Some y=>x=?y|_,_=>false end.
  Lemma equal a b:same a b=true <-> a=b.
  Proof.
    destruct a as [x|],b as [y|];cbn [same];try (split;congruence).
    rewrite N.eqb_eq. split;congruence.
  Qed.
  Definition read a c m:=if c=?0 then EchoStation.value a m else None.
  Definition resume (q:EchoChoice.command) c:=match q with None=>c=?0|_=>true end.
  Lemma continues a q c:EchoChoice.key a=q -> c<=7 -> resume q c=true -> Session.may_continue a c.
  Proof.
    intro E. subst q. intros B K. split;[lia|]. intro H.
    unfold EchoChoice.key in K. rewrite H in K. exact (proj1 (N.eqb_eq _ _) K).
  Qed.
  Fixpoint check g io first prev cs:=
    match cs with
    | []=>match EchoChoice.mandatory g first with None=>true|_=>false end
    | c::tail=>
      match EchoChoice.choose g first (input c) with
      | None=>false
      | Some a=>
        match Rapid.run io (clocks c) (EchoGuest.reset g prev a) with
        | None=>false
        | Some (m,s,k)=>
          (s=?status c) && (k=?clocks c) && (s<=?7) &&
          same (read a s m) (bits c) && agree (events (fst m)) (calls c) &&
            match tail with
            | []=>true|_=>resume (input c) s end && check g io false (Some m) tail end end
    end.
  Definition execution g:=check g (Protection.limited false (EchoGuest.device g)).
  Lemma succeeded g prev original a fuel m s k:
    HostModule.ready g -> RamPort.both EchoRam.paired prev original ->
    Rapid.run (Protection.limited false (EchoGuest.device g))
      fuel (EchoGuest.reset g prev a)=Some (m,s,k) ->
    exists z,EchoWire.performs g original a z /\ EchoRam.paired m (Closed.state z) /\
      Closed.status z=s /\ N.of_nat (Closed.clocks z)=k.
  Proof.
    intros V B E.
    destruct (Burst.sound _ _ _ (Burst.restrict _ _ _ false (EchoGuest.service g))
      _ _ _ _ _ _ (EchoGuest.load g a _ _ V B) (Rapid.refine _ _ _ _ E))
      as [z [G [P [H K]]]].
    exists z. rewrite <-K,Nat2N.id in G. exact (conj G (conj P (conj H K))).
  Qed.
  Lemma returns a (z:Closed.result EchoRam.model) m c:EchoChoice.key a=input c ->
    Closed.status z=status c -> N.of_nat (Closed.clocks z)=clocks c ->
    EchoRam.paired m (Closed.state z) -> read a (Closed.status z) m=bits c ->
    events (fst m)=calls c -> output (a,z)=c.
  Proof.
    intros K H T M R L. destruct c;cbn [input status clocks bits calls] in K,H,T,R,L.
    unfold read in R. unfold output. cbn [fst snd]. rewrite <-K,<-H,<-T,<-R,<-L.
    destruct (Closed.state z) as [y j]. rewrite (proj1 M). f_equal.
    now rewrite (EchoStation.result _ _ _ _ M).
  Qed.
  Theorem replay g first prev cs:HostModule.ready g -> execution g first prev cs=true ->
    forall original,RamPort.both EchoRam.paired prev original ->
    exists ts,EchoWire.sequence g first original ts /\ map output ts=cs /\ EchoHistory.outcomes ts=true.
  Proof.
    intro V. unfold execution. revert first prev.
    induction cs as [|c cs IH];intros first prev E original B;cbn [check] in E.
    - exists []. repeat split. apply EchoWire.stop,EchoChoice.optional.
      destruct (EchoChoice.mandatory g first);[discriminate|reflexivity].
    - destruct (EchoChoice.choose _ _ _) as [a|] eqn:L;[|discriminate].
      destruct (EchoChoice.allowed _ _ _ _ L) as [A K].
      destruct (Rapid.run _ _ _) as [[[m s] k]|] eqn:R;[|discriminate].
      rewrite !andb_true_iff,!N.eqb_eq,N.leb_le,equal,exact_log in E.
      destruct E as [[[[[[H G] D] W] Q] U] E].
      destruct (succeeded g prev original a _ m s k V B R) as [z [J [M [T I]]]].
      destruct (IH false (Some m) E (Some (Closed.state z)) M) as [ts [S [F O]]].
      exists ((a,z)::ts). split.
      + econstructor;[exact A|exact J| |exact S].
        intro N. rewrite T. apply (continues _ _ _ K D). subst cs. now destruct ts.
      + split.
        * cbn [map]. rewrite F. f_equal. apply (returns _ _ m _ K);[congruence|congruence|exact M| |exact Q].
          now rewrite T.
        * unfold EchoHistory.outcomes in O|-*. cbn [forallb snd]. now rewrite T,(proj2 (N.leb_le _ _) D),O.
  Qed.
  Definition test e cs:=
    (RapidBoot.result e=?1) &&
    match EchoProof.choose e with
    | None=>false
    | Some (g,_)=>execution g true None cs end.
  Definition claim e cs:=
    exists g us ts,EchoProof.input e g us /\ RapidBoot.verified e /\
      EchoWire.sequence g true None ts /\ map output ts=cs /\
      EchoProof.covered e g us ts /\ EchoProof.reductions e g us ts.
  Theorem checked e cs:RapidBoot.verified e -> test e cs=true -> claim e cs.
  Proof.
    intros V. unfold test. rewrite andb_true_iff,N.eqb_eq.
    destruct (EchoProof.choose e) as [[g us]|] eqn:L;intros [K E];[|discriminate].
    pose proof (EchoProof.selected _ _ _ L) as I.
    destruct (replay _ _ _ _ (proj1 I) E None Logic.I) as [ts [T [Q O]]].
    pose proof (EchoProof.complete _ _ _ _ I V K T) as J.
    exists g,us,ts. exact (conj I (conj V (conj T (conj Q (conj J (EchoProof.observed _ _ _ _ J O)))))).
  Qed.
  Lemma mapping {A B} (f:A->B) (F:forall x y,f x=f y -> x=y) xs ys:
    map f xs=map f ys -> xs=ys.
  Proof.
    revert ys. induction xs as [|x xs IH];destruct ys as [|y ys];cbn;try congruence.
    intro E. injection E as H K. now rewrite (F _ _ H),(IH _ K).
  Qed.
  Theorem faithful x y:events x=events y -> x=y.
  Proof.
    unfold events. rewrite !rev_append_rev,!app_nil_r.
    intro H. apply (mapping _ (mapping _ Runner.faithful)) in H.
    apply (f_equal (@rev _)) in H. now rewrite !rev_involutive in H.
  Qed.
End EchoCheck.
