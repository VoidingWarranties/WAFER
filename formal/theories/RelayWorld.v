(* SPDX-License-Identifier: Apache-2.0 *)
(* Persistent registry and WasmCert store for linked scripts. The
   script itself gives the original byte vectors and the expected
   values, traps and failure phases. Verification takes place in order. *)
From Sable Require Export RelayFixed HostCatalog Entry.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func contexts interpreter_ctx.
From Coq Require Import List NArith ZArith Bool Lia Relations.Relation_Operators.
Import ListNotations.
Module RelayWorld.
  Local Open Scope N_scope.
  Import EchoHost.
  Definition key:=option name.
  Record guest:=Guest {
    binary:list N; file:Binary.file; imports:list extern_t; exports:list extern_t;
    bindings:list v_ext; allocation:instance; exposed:list module_export }.
  Record world:=World {
    history:calls; live:store; directory:Catalog.directory;
    active:option guest; names:list (name*guest) }.
  Definition begin_with e:=World [] (HostCatalog.store e) (HostCatalog.directory e) None [].
  Fixpoint named k (xs:list (name*guest)):option guest:=match xs with
    | []=>None
    | (j,g)::tail=>if Mvp.names_equal k j then Some g else named k tail end.
  Definition current w (k:key):=match k with
    | None=>active w|Some j=>named j (names w) end.
  Definition commit w x s:=World x s (directory w) (active w) (names w).
  Definition publish w (k:key) g:=
    World (history w) (live w) (directory w) (Some g)
      (match k with None=>names w|Some j=>(j,g)::names w end).
  Definition register w nm g:=
    let add:=map (fun e=>((nm,modexp_name e),modexp_desc e)) (exposed g) in
    World (history w) (live w) (directory w++add) (active w) (names w).
  Definition global w g label:=
    match Exports.lookup label (exposed g) with
    | Some (MED_global (Mk_globalidx i))=>option_map g_val (nth_error (s_globals (live w)) i)
    | _=>None end.
  Definition select g (nm:key) vs:=
    match nm with
    | None=>match vs with []=>Entry.start (file g)|_=>None end
    | Some k=>Entry.request (file g) (exports g) (map Byte.to_N k) (map Linear.raw vs)
    end.
  Definition target g a:=nth_error (inst_funcs (allocation g)) (Session.index a).
  Definition request g nm args a addr:=
    select g nm args=Some a /\ Session.key a=nm /\ Session.args a=args /\
    target g a=Some addr /\
    match nm with
    | None=>Instantiate.start (Binary.ast (file g)) (allocation g)=Some addr
    | Some k=>Exports.lookup k (exposed g)=Some (Exports.func addr)
    end.
  Definition address g nm:=match nm with
    | None=>Instantiate.start (Binary.ast (file g)) (allocation g)
    | Some k=>match Exports.lookup k (exposed g) with
      | Some (MED_func (Mk_funcidx a))=>Some a|_=>None end end.
  Definition key_eq (k q:key):{k=q}+{k<>q}.
  Proof. decide equality. exact (Mvp.names_equal _ _). Defined.
  Definition arguments:=list_eq_dec value_eq_dec.
  Definition same_result (r t:result):bool:=match r,t with
    | result_trap,result_trap=>true
    | result_values xs,result_values ys=>if arguments xs ys then true else false
    | _,_=>false end.
  Definition permit g nm args a addr:bool:=
    if key_eq (Session.key a) nm then
    if arguments (Session.args a) args then
      match address g nm with Some b=>Nat.eqb addr b|None=>false end
    else false else false.
  Lemma received g nm args a addr:select g nm args=Some a ->
    target g a=Some addr -> permit g nm args a addr=true -> request g nm args a addr.
  Proof.
    unfold permit. intros S T. destruct (key_eq _ _) as [K|K];[|discriminate].
    destruct (arguments _ _) as [U|U];[|discriminate].
    intro P. refine (conj S (conj K (conj U (conj T _)))).
    destruct nm as [n|];unfold address in P.
    - destruct (Exports.lookup n _) as [[[i]|[j]|[k]|[l]]|];try discriminate.
      apply Nat.eqb_eq in P. subst. reflexivity.
    - destruct (Instantiate.start _ _) as [i|];[|discriminate].
      apply Nat.eqb_eq in P. subst. reflexivity.
  Qed.
  Lemma result_eq r t:same_result r t=true -> r=t.
  Proof.
    destruct r,t;cbn [same_result];try discriminate;[|reflexivity].
    destruct (arguments _ _);congruence.
  Qed.
  Record ticket:=Ticket {count:N; catalog:list N; moves:N}.
  Inductive stage:=Published|Stopped|Missing|Segment|Invalid.
  Inductive action:=
  | Add (id:key) (xs:list N) (proof:ticket) (out:stage)
  | Bind (id:key) (nm:name)
  | Read (id:key) (nm:name) (v:value)
  | Call (id:key) (nm:name) (vs:list value) (r:result).
  Record transfer:=Transfer {
    origin:world; owner:guest; task:Session.request; entry:nat;
    callbacks:calls; final:store; answer:result }.
  Record boot:=Boot {
    prior:world; source:list N; advice:ticket; verdict:@Install.status hf }.
  Record policy:=Policy {load_ok:boot->Prop; turn_ok:transfer->Prop}.
  Record checker:=Checker {load:boot->bool; turn:transfer->bool}.
  Definition correct c p:=
    (forall w xs t v,@Install.spec hf service (live w) (directory w) Receipt.cap xs v ->
        load c (Boot w xs t v)=true -> load_ok p (Boot w xs t v)) /\
    (forall x,RelayFixed.fixed (live (origin x)) (final x) -> turn c x=true -> turn_ok p x).
  Local Notation reduces:=(@reduce_trans hf service).
  Definition returned p w g nm vs r v:=exists a addr y u,
    request g nm vs a addr /\
    reduces (history w,live w,empty_frame,v_to_e_list vs++[AI_invoke addr])
      (y,u,empty_frame,result_to_stack r) /\
    turn_ok p (Transfer w g a addr y u r) /\
    v=commit w y u.
  Definition invoke c w g nm vs r:option world:=
    match select g nm vs with
    | Some a=>match target g a with
      | Some addr=>if permit g nm vs a addr then
        match RelaySteps.invoke 512 (history w) (live w) addr vs with
        | Some (y,u,z)=>if same_result z r && turn c (Transfer w g a addr y u r)
            then Some (commit w y u) else None
        | None=>None end else None
      | None=>None end
    | None=>None end.
  Theorem returned_ok c p:correct c p ->
    forall w g nm vs r v,invoke c w g nm vs r=Some v -> returned p w g nm vs r v.
  Proof.
    intros [_ A] w g nm vs r v. unfold invoke.
    destruct (select g nm vs) as [a|] eqn:S;[|discriminate].
    destruct (target g a) as [i|] eqn:T;[|discriminate].
    destruct (permit g nm vs a i) eqn:D;[|discriminate].
    destruct (RelaySteps.invoke _ _ _ _ _) as [[[y u] z]|] eqn:V;[|discriminate].
    destruct (same_result z r && _) eqn:L;[|discriminate].
    apply andb_true_iff in L. destruct L as [E K]. apply result_eq in E. subst z.
    injection 1 as <-. exists a,i,y,u.
    exact (conj (received _ _ _ _ _ S T D)
      (conj (RelaySteps.executes _ _ _ _ _ _ _ _ V) (conj (A (Transfer w g a i y u r) (RelayFixed.invoke _ _ _ _ _ _ _ _ V) K) eq_refl))).
  Qed.
  Definition attempt p w xs t v:=
    @Install.spec hf service (live w) (directory w) Receipt.cap xs v /\
    load_ok p (Boot w xs t v).
  Definition opened p w g k (start:option nat) out u:=
    match start,out with
    | None,Published=>u=publish w k g
    | Some _,Published=>exists v,returned p w g None [] (result_values []) v /\ u=publish v k g
    | Some _,Stopped=>returned p w g None [] result_trap u
    | _,_=>False end.
  Definition prepared p w k xs t out u:=
    (exists r,attempt p w xs t (Install.Failed r) /\ u=w /\
        ((r=Install.Unlinked /\ out=Missing) \/ (r=Install.Segment /\ out=Segment) \/ (r=Install.Invalid /\ out=Invalid))) \/
    exists b is es vs s i ex st,
      attempt p w xs t (Install.Success b is es vs (s,i,ex,st)) /\
      opened p (commit w (history w) s) (Guest xs b is es vs i ex) k st out u.
  Inductive effect p:world->action->world->Prop:=
    | add w k xs t r u:prepared p w k xs t r u -> effect p w (Add k xs t r) u
    | bind w id nm g:current w id=Some g -> effect p w (Bind id nm) (register w nm g)
    | read w id nm v g:current w id=Some g -> global w g nm=Some v ->
        effect p w (Read id nm v) w
    | call_guest w id nm vs r g u:current w id=Some g -> returned p w g (Some nm) vs r u ->
        effect p w (Call id nm vs r) u.
  Inductive script p:world->list action->world->Prop:=
    | stop w:script p w [] w
    | more w a u tail v:effect p w a u -> script p u tail v -> script p w (a::tail) v.
  Definition start_guest c w g k (start:option nat) out:option world:=
    match start,out with
    | None,Published=>Some (publish w k g)
    | Some _,Published=>option_map (fun v=>publish v k g) (invoke c w g None [] (result_values []))
    | Some _,Stopped=>invoke c w g None [] result_trap
    | _,_=>None end.
  Definition install c w k xs t out:option world:=
    let r:=@Install.run hf (live w) (directory w) Receipt.cap xs in
    if load c (Boot w xs t r) then match r with
    | Install.Failed why=>match why,out with
      | Install.Unlinked,Missing|Install.Segment,Segment|Install.Invalid,Invalid=>Some w
      | _,_=>None end
    | Install.Success b is es vs (s,i,ex,st)=>
      start_guest c (commit w (history w) s) (Guest xs b is es vs i ex) k st out end
    else None.
  Definition next c w a:=match a with
    | Add k xs t r=>install c w k xs t r
    | Bind id nm=>option_map (register w nm) (current w id)
    | Read id nm v=>match current w id with
      | Some g=>match global w g nm with
        | Some x=>if value_eq_dec x v then Some w else None
        | None=>None end
      | None=>None end
    | Call id nm vs r=>match current w id with
      | Some g=>invoke c w g (Some nm) vs r
      | None=>None end end.
  Fixpoint run c w actions:=match actions with
    | []=>Some w
    | a::tail=>match next c w a with Some v=>run c v tail|None=>None end end.
  Definition check c w actions:=match run c w actions with Some _=>true|None=>false end.
  Section Correct.
    Context (c:checker) (p:policy).
    Hypothesis A:correct c p.
    Lemma start_ok w g k st out u:start_guest c w g k st out=Some u ->
      opened p w g k st out u.
    Proof.
      destruct st,out;cbn [start_guest opened];try discriminate.
      - destruct (invoke c _ _ _ _ _) as [y|] eqn:E;[|discriminate].
        injection 1 as <-. exists y. exact (conj (returned_ok _ _ A _ _ _ _ _ _ E) eq_refl).
      - exact (returned_ok _ _ A _ _ _ _ _ _).
      - injection 1 as <-. reflexivity.
    Qed.
    Lemma install_ok w k xs t out u:install c w k xs t out=Some u ->
      prepared p w k xs t out u.
    Proof.
      pose proof (@Install.sound hf service (history w) (live w) (directory w) Receipt.cap xs) as M.
      unfold install. destruct (@Install.run hf (live w) (directory w) Receipt.cap xs)
        as [why|b is es vs [[[s i] ex] st]];destruct (load c _) eqn:E;try discriminate.
      - intro T. left. exists why. split;[exact (conj M (proj1 A w xs t _ M E))|].
        destruct why,out;try discriminate T;injection T as <-;intuition.
      - intro T. right. exists b,is,es,vs,s,i,ex,st.
        exact (conj (conj M (proj1 A w xs t _ M E)) (start_ok _ _ _ _ _ _ T)).
    Qed.
    Theorem valid w a u:next c w a=Some u -> effect p w a u.
    Proof.
      destruct a as [k xs t r|id nm|id nm v|id nm vs r];cbn [next].
      - intro T. exact (add _ _ _ _ _ _ _ (install_ok _ _ _ _ _ _ T)).
      - destruct (current w id) as [g|] eqn:P;[|discriminate].
        injection 1 as <-. exact (bind _ _ _ _ _ P).
      - destruct (current w id) as [g|] eqn:P;[|discriminate].
        destruct (global w g nm) as [x|] eqn:U;[|discriminate].
        destruct (value_eq_dec x v) as [->|N];[|discriminate].
        injection 1 as <-. exact (read _ _ _ _ _ _ P U).
      - destruct (current w id) as [g|] eqn:P;[|discriminate].
        intro T. exact (call_guest _ _ _ _ _ _ _ _ P (returned_ok _ _ A _ _ _ _ _ _ T)).
    Qed.
    Theorem sequence w acts v:run c w acts=Some v -> script p w acts v.
    Proof.
      revert w. induction acts as [|a acts IH];intro w;cbn [run].
      - injection 1 as <-. constructor.
      - destruct (next c w a) as [u|] eqn:E;[|discriminate]. intro G.
        exact (more _ _ _ _ _ _ (valid _ _ _ E) (IH _ G)).
    Qed.
    Theorem certify w acts:check c w acts=true -> exists v,script p w acts v.
    Proof.
      unfold check. destruct (run c w acts) as [v|] eqn:E;[|discriminate].
      intro. exists v. exact (sequence _ _ _ E).
    Qed.
  End Correct.
End RelayWorld.
