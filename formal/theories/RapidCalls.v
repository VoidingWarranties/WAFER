(* SPDX-License-Identifier: Apache-2.0 *)
(* A replay entry specifies external arguments, the raw return or
   trap status and the exact number of clocks. The device, the entry
   and each subsequent store come from the original bytes. *)
From Sable Require Export RapidBoot StationWire.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module RapidCalls.
  Local Open Scope N_scope.
  Local Opaque Rapid.run QuickLogic.update RamGuest.device Compact.predict.
  Local Notation y:=Snapshot.store.
  Local Notation turn:=(Session.request*Closed.result y)%type.
  Record observation:=Seen {input:RamTurns.command; clocks:N; status:N; value:option N}.
  Definition answer c:=RamTurns.Reply (input c) (status c) (value c).
  Definition output (t:turn):=
    let r:=RamTurns.visible t in Seen (RamTurns.requested r)
      (N.of_nat (Closed.clocks (snd t))) (RamTurns.status r) (RamTurns.returned r).
  Definition same a b:=match a,b with
    | None,None=>true|Some x,Some y=>x=?y|_,_=>false end.
  Lemma equal a b:same a b=true <-> a=b.
  Proof.
    destruct a as [x|],b as [y|];cbn [same];try (split;congruence).
    rewrite N.eqb_eq. split;congruence.
  Qed.
  Definition read a c m:=
    if c=?0 then match Session.result a with
    | Some _=>Some (IndexRam.data m 2 0)|None=>None end else None.
  Definition resume q c:=match q:RamTurns.command with None=>c=?0|_=>negb (c=?10) end.
  Lemma continues a q c:RamTurns.key a=q -> resume q c=true -> Session.may_continue a c.
  Proof.
    intros K R. apply (RamTurns.again _ _ _ K).
    destruct q;unfold resume in R;unfold RamTurns.usable;
      [now rewrite negb_true_iff,N.eqb_neq in R|now rewrite N.eqb_eq in R].
  Qed.
  Definition lookup g first cmd:=
    match (if first:bool then Station.boot g else None),(cmd:RamTurns.command) with
    | Some a,None=>Some a
    | None,Some (n,vs)=>Station.lookup g n vs
    | _,_=>None end.
  Definition ready g first:=match Station.boot g with Some _=>negb first|None=>true end.
  Fixpoint check g io first prev cs:=
    match cs with
    | []=>ready g first
    | c::tail=>
      match lookup g first (input c) with
      | None=>false
      | Some a=>
        match Rapid.run io (clocks c) (RamGuest.reset (Station.file g) prev a) with
        | None=>false
        | Some (m,s,k)=>
          (s=?status c) && (k=?clocks c) && same (read a s m) (value c) &&
            match tail with
            | []=>true|_=>resume (input c) s end && check g io false (Some m) tail end end
    end.
  Definition execution xs:=
    check (RamTurns.image xs)
      (Protection.limited false (RamGuest.device xs (BenchDemo.file xs))).
  Lemma succeeded xs prev original a fuel m s k:
    StationEnd.valid xs -> RamPort.both IndexRam.models prev original ->
    Rapid.run (Protection.limited false (RamGuest.device xs (BenchDemo.file xs)))
      fuel (RamGuest.reset (BenchDemo.file xs) prev a)=Some (m,s,k) ->
    exists z,BenchDemo.physical xs original a z /\ IndexRam.models m (Closed.state z) /\
      Closed.status z=s /\ N.of_nat (Closed.clocks z)=k.
  Proof.
    intros [T [V _]] B E.
    destruct (Burst.sound _ _ _ (Burst.restrict _ _ _ false (RamGuest.service xs (BenchDemo.file xs)))
      _ _ _ _ _ _ (RamGuest.load xs _ _ a _ _ T V B) (Rapid.refine _ _ _ _ E))
      as [z [G [P [H K]]]].
    exists z. rewrite <-K,Nat2N.id in G. exact (conj G (conj P (conj H K))).
  Qed.
  Lemma returns a z m c:RamTurns.key a=input c -> Closed.status z=status c ->
    N.of_nat (Closed.clocks z)=clocks c -> IndexRam.models m (Closed.state z) ->
    read a (Closed.status z) m=value c -> output (a,z)=c.
  Proof.
    intros K H T M R. unfold output. rewrite (RamTurns.response [] _ _ _ _ _ K H M).
    destruct c;cbn in K,H,T,R|-*. rewrite T,<-H,<-R. reflexivity.
  Qed.
  Theorem replay xs first prev cs:StationEnd.valid xs -> execution xs first prev cs=true ->
    forall original,RamPort.both IndexRam.models prev original ->
    exists ts,BenchDemo.sequence xs first original ts /\ map output ts=cs.
  Proof.
    intro V. unfold execution. revert first prev.
    induction cs as [|c cs IH];intros first prev E original B;cbn [check] in E.
    - exists []. split;[constructor|reflexivity]. intro H. subst first.
      apply Entry.absent.
      unfold ready in E. change (Station.boot (RamTurns.image xs)=None).
      destruct (Station.boot _);[discriminate|reflexivity].
    - destruct (lookup _ _ _) as [a|] eqn:L;[|discriminate].
      destruct (RamTurns.allowed xs first (input c) a L) as [A K].
      destruct (Rapid.run _ _ _) as [[[m s] k]|] eqn:R;[|discriminate].
      rewrite !andb_true_iff,!N.eqb_eq,equal in E. destruct E as [[[[H G] W] U] E].
      destruct (succeeded xs prev original a _ m s k V B R) as [z [J [M [T I]]]].
      destruct (IH false (Some m) E (Some (Closed.state z)) M) as [ts [S F]].
      exists ((a,z)::ts). split.
      + econstructor;[exact A|exact J| |exact S].
        intro N. rewrite T. apply (continues _ _ _ K). subst cs. now destruct ts.
      + cbn [map]. rewrite F. f_equal. apply (returns _ _ m _ K);[congruence|congruence|exact M|].
        now rewrite T.
  Qed.
  Definition closed xs:=BootReplay.bounded xs &&
    match Compact.predict [] Receipt.cap xs with
    | Compact.Prepared b [] _ []=>ClosedSource.fits xs b
    | _=>false end.
  Lemma valid xs:closed xs=true -> BenchDemo.usable xs.
  Proof.
    unfold closed,BenchDemo.usable,BenchDemo.file,BenchDemo.exports,BenchDemo.decode.
    rewrite andb_true_iff. intros [B E]. split;[exact B|].
    destruct (Compact.predict _ _ _) as [r|b [|i is] es [|v vs]];try discriminate.
    exact (conj E eq_refl).
  Qed.
  Lemma allowed xs n:BenchDemo.usable xs -> BootReplay.delivered xs 0 [] n 1 ->
    StationEnd.valid xs.
  Proof.
    intros [B [F C]] D.
    destruct (BenchBoot.accepted _ _ _ _ (proj1 (BootReplay.small _) B) D C
      (Bench.State (fun _=>false) (fun _=>false)) _ (Bench.available _)) as [z [v L]].
    eapply StationEnd.confirmed;[|exact F]. unfold StationEnd.issued.
    rewrite (proj2 (proj1 (proj2 (proj1 L)))). exact L.
  Qed.
  Definition certificate xs n cs:=
    (exists ts,BenchDemo.sequence xs true None ts /\ map output ts=cs) /\
    StationWire.exercises xs n (map answer cs).
  Theorem witnesses xs n cs:BootReplay.delivered xs 0 [] n 1 ->
    closed xs=true -> execution xs true None cs=true -> certificate xs n cs.
  Proof.
    intros D P R. pose proof (valid _ P) as U.
    destruct (replay xs _ _ _ (allowed _ _ U D) R None I) as [ts [S E]].
    split;[exists ts;exact (conj S E)|].
    rewrite <-E,map_map. replace (map (fun x=>answer (output x)) ts) with
      (map RamTurns.visible ts);[exact (StationWire.build _ _ _ U D S)|].
    apply map_ext. intros [a z]. reflexivity.
  Qed.
  Definition eligible e:=
    match RapidBoot.count e,RapidBoot.catalog e,RapidBoot.result e with
    | 0,[],1=>true|_,_,_=>false end.
  Definition test e cs:=
    if eligible e then closed (RapidBoot.bytes e) && execution (RapidBoot.bytes e) true None cs
    else match cs with []=>true|_=>false end.
  Definition claim e cs:=RapidBoot.verified e /\
    if eligible e then certificate (RapidBoot.bytes e) (RapidBoot.clocks e) cs else cs=[].
  Lemma verified e cs:RapidBoot.verified e -> test e cs=true -> claim e cs.
  Proof.
    intros V R. split;[exact V|]. unfold test in R. destruct (eligible e) eqn:E.
    - apply andb_true_iff in R as [B T]. eapply witnesses;[|exact B|exact T].
      destruct V as [_ [_ [_ [_ D]]]]. unfold eligible in E.
      destruct (RapidBoot.count e), (RapidBoot.catalog e), (RapidBoot.result e) as [|[s0|s0|]];
        try discriminate;exact D.
    - destruct cs;[reflexivity|discriminate].
  Qed.
  Fixpoint tests es ss:=
    match es,ss with
    | [],[]=>true
    | e::es',cs::ss'=>test e cs && tests es' ss'
    | _,_=>false end.
  Theorem verify es ss:Forall RapidBoot.verified es -> tests es ss=true -> Forall2 claim es ss.
  Proof.
    intro E. revert ss. induction E;intros [|cs ss] R;try discriminate;constructor;
      apply andb_true_iff in R as [T K];[exact (verified _ _ H T)|exact (IHE _ K)].
  Qed.
End RapidCalls.
