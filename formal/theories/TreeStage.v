(* SPDX-License-Identifier: Apache-2.0 *)
(* The private evaluator makes the decision. The store recovers the
   decoded descriptors and external types from the immutable source.
   It never executes the body type checker in this path. *)
From Sable Require Export TreeDelivery EchoGuest.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World Sable.Display.Display.
Module TreeStage.
  Import Sapling HostModule.
  Local Open Scope N_scope.
  Local Opaque Request.prepare TreeBoot.program TreeImage.firmware Closed.run
    Binary.decode Compact.predict Claims.link HostModule.install.
  Fixpoint pos (t:tree):option positive:=match t with
    | T=>Some xH | P T y=>option_map xO (pos y)
    | P (P T T) y=>option_map xI (pos y) | _=>None end.
  Definition word (t:tree):option N:=match t with
    | T=>Some 0 | P T y=>option_map Npos (pos y) | _=>None end.
  Fixpoint unpack (t:tree):option (list N):=match t with
    | T=>Some []
    | P x y=>match word x,unpack y with Some a,Some b=>Some (a::b)|_,_=>None end end.
  Definition output s:=match s with
    | TreeStore.Store [x] []=>unpack x | _=>None end.
  Lemma pos_ok x:pos (e_positive x)=Some x.
  Proof. induction x;cbn [e_positive pos];try rewrite IHx;reflexivity. Qed.
  Lemma word_ok x:word (e_N x)=Some x.
  Proof. destruct x;[reflexivity|]. cbn [word e_N]. now rewrite pos_ok. Qed.
  Lemma complete ws:output (TreeImage.final ws)=Some ws.
  Proof.
    change (unpack (TreeBoot.bytes ws)=Some ws). induction ws as [|w ws IH];[reflexivity|].
    change (unpack (P (e_N w) (TreeBoot.bytes ws))=Some (w::ws)).
    cbn [unpack]. now rewrite word_ok,IH.
  Qed.
  Definition types_of (m:module):=
    match gather_m_f_types (mod_types m) (mod_funcs m),
          module_imports_typer (mod_types m) (mod_imports m) with
    | Some fs,Some is=>option_map (fun es=>(is,es))
        (module_exports_typer (ModuleTypes.env m is fs) (mod_exports m))
    | _,_=>None end.
  Lemma types_ok m is es:Mvp.typing m is es -> types_of m=Some (is,es).
  Proof.
    intros [T _]. destruct (ModuleTypes.typed _ _ _ T) as [fs [F _]].
    destruct m as [tys us ts ms gs els ds st ims exs].
    destruct T as (fts&gts&U&V&M&G&E&D&S&I&X).
    destruct (ModuleTypes.globs _ _ _ G) as [Hg _]. subst gts.
    match type of U with Forall2 (module_func_typing ?c) _ _ =>
      destruct (ModuleTypes.funcs c _ _ eq_refl eq_refl U) as [H _] end.
    pose proof (ModuleTypes.imports _ _ _ I) as K.
    pose proof (ModuleTypes.exports _ _ _ X) as L.
    cbn [tc_types_t] in H,K. cbn [mod_funcs mod_types] in F.
    rewrite H in F. injection F as <-.
    unfold types_of. cbn [mod_types mod_funcs mod_imports mod_exports]. rewrite H,K.
    unfold ModuleTypes.env. cbn [mod_types mod_globals mod_tables mod_mems].
    change (fun t=>modtab_type t) with modtab_type in L. now rewrite L.
  Qed.
  Inductive verdict:=
  | Admit (g:guest)
  | Reject (r:Install.reason)
  | Full
  | BadCatalog
  | Fault.
  Definition grant xs e k rows:=
    match Binary.decode xs with
    | Some b=>match types_of (Binary.ast b) with
      | Some (is,es)=>match Claims.link e (Binary.ast b) is with
        | Some us=>let rs:=Journal.rows b us in
          if (k=?Journal.start b) && (Declarations.len rs<=?Receipt.events) &&
             Receipt.same rows (Journal.stream rs) then
             match install xs e b is es with Some g=>Admit g|None=>Full end
          else Fault
        | _=>Fault end
      | _=>Fault end
    | _=>Fault end.
  Definition select xs e (ws:list N):=match ws with
    | 0::k::rows=>grant xs e k rows
    | [1]=>Reject Install.BadBytes
    | [2]=>Reject Install.Invalid
    | [3]=>Reject Install.Unlinked
    | [4]=>Reject Install.Segment
    | [5]=>Reject Install.Exhausted
    | _=>Fault end.
  Definition decide xs n ys ws:=match CatalogBytes.decode n ys with
    | Some e=>select xs e ws
    | None=>if Receipt.same ws [6] then BadCatalog else Fault end.
  Definition finish xs n ys (z:Closed.result (TreeBus.slots*TreeStore.store)):=
    if (Closed.status z=?0) && (TreeBus.x0 (fst (Closed.state z))=?0) then
      match output (snd (Closed.state z)) with Some ws=>decide xs n ys ws|_=>Fault end
    else Fault.
  Lemma delivered xs n ys z ws:TreeDelivery.outcome z ws ->
    finish xs n ys z=decide xs n ys ws.
  Proof.
    intros [H [X D]]. unfold finish. now rewrite H,X,D,complete.
  Qed.
  Definition expected e xs p:=
    match p with
    | Compact.Rejected r=>Reject r
    | Compact.Prepared b is es us=>
      if Declarations.len (Journal.rows b us)<=?Receipt.events then
        match install xs e b is es with
        | Some g=>Admit g
        | None=>Full end
      else Reject Install.Exhausted end.
  Local Notation h:=EchoHost.service.
  Local Notation store:=HostCatalog.store.
  Local Notation dir:=HostCatalog.directory.
  Definition corr e xs:=TreeBoot.correct h (store e) (dir e) e xs.
  Lemma matches e xs p:corr e xs p ->
    select xs e (TreeBoot.answer p)=expected e xs p.
  Proof.
    destruct p as [r|b is es us];[destruct r;reflexivity|].
    intros [vs [_ [K [[B [_ T]] _]]]]. apply Binary.exact in B.
    unfold TreeBoot.answer,expected. destruct (_<=?_) eqn:C;[|reflexivity].
    cbn [select]. unfold grant.
    rewrite B,(types_ok _ _ _ T),K,N.eqb_refl,C.
    rewrite (proj2 (Receipt.equal _ _) eq_refl). reflexivity.
  Qed.
  Lemma prediction e xs p: Compact.predict e Receipt.cap xs=p <-> corr e xs p.
  Proof. exact (TreeBoot.interpretation h [] _ _ _ _ (HostCatalog.agreement e) p). Qed.
  Theorem exact xs n ys z:TreeDelivery.outcome z (Request.prepare (xs,n,ys)) ->
    finish xs n ys z=match CatalogBytes.decode n ys with
      | Some e=>expected e xs (Compact.predict e Receipt.cap xs)
      | None=>BadCatalog end.
  Proof.
    intro D. rewrite (delivered _ _ _ _ _ D),TreeBoot.value. unfold decide.
    destruct (CatalogBytes.decode n ys) as [e|];[|reflexivity].
    apply matches. now apply prediction.
  Qed.
  Definition fits b us:=Declarations.len (Journal.rows b us)<=Receipt.events.
  Definition accepted e xs g:=
    exists b is es us, corr e xs (Compact.Prepared b is es us) /\
      fits b us /\ install xs e b is es=Some g.
  Definition denied e xs r:=Install.rejected h (store e) (dir e) Receipt.cap xs r \/
    (r=Install.Exhausted /\ exists b is es us,corr e xs (Compact.Prepared b is es us) /\
        TreeBoot.extra b us).
  Definition exhausted e xs:=exists b is es us vs,corr e xs (Compact.Prepared b is es us) /\
    fits b us /\ HostLink.installed e xs b is es vs /\
    HostFit.room (HostCatalog.contents e) xs b is vs=false.
  Definition decision xs n ys v:=match CatalogBytes.decode n ys,v with
    | Some e,Admit g=>accepted e xs g
    | Some e,Reject r=>denied e xs r
    | Some e,Full=>exhausted e xs
    | None,BadCatalog=>True
    | _,_=>False end.
  Lemma correct e xs p: corr e xs p ->
    match expected e xs p with
    | Admit g=>accepted e xs g
    | Reject r=>denied e xs r
    | Full=>exhausted e xs
    | _=>False end.
  Proof.
    intro C. destruct p as [r|b is es us];[now left|].
    unfold expected. destruct (N.leb_spec (Declarations.len (Journal.rows b us)) Receipt.events).
    - destruct (install xs e b is es) as [g|] eqn:E.
      + exists b,is,es,us. split;[exact C|]. now split.
      + destruct (proj1 (space _ _ _ _ _ _ (proj2 (prediction _ _ _) C)) E)
          as [vs [I L]]. exists b,is,es,us,vs. split;[exact C|].
        split;[exact H|now split].
    - right. split;[reflexivity|]. exists b,is,es,us. split;[exact C|].
      unfold TreeBoot.extra. lia.
  Qed.
  Theorem classified xs n ys z v:TreeDelivery.outcome z (Request.prepare (xs,n,ys)) ->
    (finish xs n ys z=v <-> decision xs n ys v).
  Proof.
    intro K. rewrite (exact _ _ _ _ K). unfold decision.
    destruct (CatalogBytes.decode n ys) as [e|];[|destruct v;split;try discriminate;tauto || reflexivity].
    split.
    - intros <-. apply correct. now apply prediction.
    - destruct v as [g|r| | | ];try contradiction.
      + intros [b [is [es [us [C [F E]]]]]]. apply prediction in C.
        unfold fits in F. rewrite C. unfold expected. now rewrite (proj2 (N.leb_le _ _) F),E.
      + intros [R|[-> [b [is [es [us [C F]]]]]]].
        * rewrite (proj2 (prediction e xs (Compact.Rejected r)) R). reflexivity.
        * apply prediction in C. unfold TreeBoot.extra in F. rewrite C.
          unfold expected. now rewrite (proj2 (N.leb_gt _ _) F).
      + intros [b [is [es [us [vs [C [F [I L]]]]]]]]. apply prediction in C.
        unfold fits in F. rewrite C. unfold expected.
        rewrite (proj2 (N.leb_le _ _) F),(proj2 (space _ _ _ _ _ _ C)
          (ex_intro _ vs (conj I L))). reflexivity.
  Qed.
  Definition grant_evidence xs n ys g:=
    ready g /\ code g=xs /\ CatalogBytes.decode n ys=Some (env g) /\
    Install.accepted h (initial g) (directory g) Receipt.cap xs (file g)
      (imports g) (exports g) (bindings g)
      (Instantiate.built (initial g) (ast g) (bindings g)) /\
    exists us, Forall2 (Claims.refers (initial g) (directory g) (env g)) (bindings g) us /\
      fits (file g) us /\ Request.prepare (xs,n,ys)=
        0::Journal.start (file g)::Journal.stream (Journal.rows (file g) us).
  Theorem granted xs n ys g:decision xs n ys (Admit g) -> grant_evidence xs n ys g.
  Proof.
    unfold decision. destruct (CatalogBytes.decode _ _) as [e|] eqn:D;[|contradiction].
    intros [b [is [es [us [C [F E]]]]]]. apply prediction in C.
    destruct (admitted _ _ _ _ _ _ _ C E) as [R [X [Y [B [I L]]]]].
    unfold grant_evidence. split;[exact R|]. split;[exact X|]. split;[now rewrite Y|].
    split;[rewrite <-X;exact (HostLink.valid _ _ _ _ _ _ (HostModule.accepted _ R))|].
    exists us. unfold initial,directory. rewrite Y,B. split.
    - pose proof (HostModule.accepted _ R) as M.
      unfold valid in M. rewrite X,Y,B,I,L in M.
      destruct (HostLink.complete _ _ _ _ _ _ C) as [vs [K [_ A]]].
      rewrite (HostLink.unique _ _ _ _ _ _ M) in K. injection K as <-. exact A.
    - split;[exact F|]. rewrite TreeBoot.value,D,C. unfold fits in F.
      unfold TreeBoot.answer. now rewrite (proj2 (N.leb_le _ _) F).
  Qed.
  Theorem total xs n ys z:TreeDelivery.outcome z (Request.prepare (xs,n,ys)) ->
    decision xs n ys (finish xs n ys z) /\ finish xs n ys z<>Fault.
  Proof.
    intro D. pose proof (proj1 (classified xs n ys z _ D) eq_refl) as H.
    split;[exact H|]. intro E. rewrite E in H. unfold decision in H.
    destruct (CatalogBytes.decode _ _);contradiction.
  Qed.
End TreeStage.
