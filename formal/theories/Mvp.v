(* SPDX-License-Identifier: Apache-2.0 *)
(* Validation for the pinned MVP interpreter profile, including
   restrictions omitted from WasmCert v1.0 module_typing. *)
From Wasm Require Import datatypes operations instantiation_spec instantiation_func.
From Sable Require Export ModuleTypes.
From Coq Require Import List Strings.Byte NArith Bool Lia.
Import ListNotations.
Module Mvp.
  Local Open Scope N_scope.
  Definition names_equal := list_eq_dec byte_eq_dec.
  Fixpoint distinct (xs:list name) : bool :=
    match xs with
    | []=>true
    | x::ys=>if in_dec names_equal x ys then false else distinct ys end.
  Definition single {A} (xs:list A) : bool :=
    match xs with []|[_]=>true|_=>false end.
  Definition limit k lim :=
    lim_min lim <= k /\
    match lim_max lim with None=>True|Some n=>lim_min lim <= n <= k end.
  Definition bounded k lim :=
    (lim_min lim <=? k) &&
    match lim_max lim with None=>true|Some n=>(lim_min lim <=? n)&&(n <=? k) end.
  Definition codomain t := let '(Tf _ rs):=t in rs.
  Definition tables m is := ext_t_tabs is ++ map modtab_type (mod_tables m).
  Definition memories m is := ext_t_mems is ++ mod_mems m.
  Definition extra m is :=
    Forall (fun t=>(length (codomain t)<=1)%nat) (mod_types m) /\
    (length (tables m is)<=1)%nat /\
    (length (memories m is)<=1)%nat /\
    Forall (fun t=>limit (2^32-1) (tt_limits t)) (tables m is) /\
    Forall (limit 65536) (memories m is) /\
    NoDup (map modexp_name (mod_exports m)) /\
    Forall (fun e=>const_exprs (ModuleTypes.restricted is) (modelem_offset e)=true) (mod_elem m) /\
    Forall (fun d=>const_exprs (ModuleTypes.restricted is) (moddata_offset d)=true) (mod_data m).
  Definition check m is :=
    seq.all (fun t=>single (codomain t)) (mod_types m) &&
    (single (tables m is) &&
    (single (memories m is) &&
    (seq.all (fun t=>bounded (2^32-1) (tt_limits t)) (tables m is) &&
    (seq.all (bounded 65536) (memories m is) &&
    (distinct (map modexp_name (mod_exports m)) &&
    (seq.all (fun e=>const_exprs (ModuleTypes.restricted is) (modelem_offset e)) (mod_elem m) &&
     seq.all (fun d=>const_exprs (ModuleTypes.restricted is) (moddata_offset d)) (mod_data m))))))).
  Lemma size {A} (xs:list A) : single xs=true <-> (length xs<=1)%nat.
  Proof. destruct xs as [|x [|y ys]]; simpl;intuition lia. Qed.
  Lemma bounds k lim : bounded k lim=true <-> limit k lim.
  Proof.
    unfold bounded,limit. destruct (lim_max lim);
      rewrite !andb_true_iff,!N.leb_le;tauto.
  Qed.
  Lemma unique xs : distinct xs=true <-> NoDup xs.
  Proof.
    induction xs as [|x xs IH]; [split;constructor|].
    cbn [distinct]. destruct (in_dec names_equal x xs).
    - split;[discriminate|intro H;inversion H;contradiction].
    - rewrite IH. split; [now constructor|intro H;inversion H;assumption].
  Qed.
  Lemma every {A} (f:A->bool) P xs :
    (forall x, f x=true <-> P x) -> (seq.all f xs=true <-> Forall P xs).
  Proof.
    intro H. rewrite ModuleTypes.all,!Forall_forall.
    split; intros K y I; apply H;apply K;assumption.
  Qed.
  Lemma checks m is : check m is=true <-> extra m is.
  Proof.
    unfold check,extra. rewrite !andb_true_iff,!size,unique.
    rewrite (every _ _ (mod_types m) (fun x=>size (codomain x))),
      (every _ _ (tables m is) (fun x=>bounds _ (tt_limits x))),
      (every _ _ (memories m is) (bounds _)),!ModuleTypes.all. reflexivity.
  Qed.
  Definition typing m is es := module_typing m is es /\ extra m is.
  Definition validate m :=
    match module_type_checker m with
    | Some (is,es)=>if check m is then Some (is,es) else None
    | None=>None end.
  Theorem exact m is es : validate m=Some (is,es) <-> typing m is es.
  Proof.
    unfold validate,typing. rewrite <- ModuleTypes.exact,<-checks.
    split.
    - destruct (module_type_checker m) as [[xs ys]|] eqn:V; [|discriminate].
      destruct (check m xs) eqn:E; [|discriminate].
      intro H; inversion H; subst. auto.
    - intros [H K]. rewrite H,K; reflexivity.
  Qed.
  Definition fits n f := Declarations.total (Declarations.locals f) <= n.
  Definition fitsb n f := Declarations.total (Declarations.locals f) <=? n.
  Definition space n m := Forall (fits n) (Binary.bodies m).
  Inductive verdict :=
  | Malformed | Locals (m:Binary.file) | Invalid (m:Binary.file)
  | Valid (m:Binary.file) (is es:list extern_t).
  Definition examine n xs :=
    match Binary.decode xs with
    | None=>Malformed
    | Some m=>
      if seq.all (fitsb n) (Binary.bodies m) then
        match validate (Binary.ast m) with
        | None=>Invalid m
        | Some (is,es)=>Valid m is es end
      else Locals m end.
  Definition outcome n xs v :=
    match v with
    | Malformed=>forall m, ~Binary.source xs m
    | Locals m=>Binary.source xs m /\ ~space n m
    | Invalid m=>Binary.source xs m /\ space n m /\ forall is es, ~typing (Binary.ast m) is es
    | Valid m is es=>Binary.source xs m /\ space n m /\ typing (Binary.ast m) is es end.
  Lemma space_check n m : seq.all (fitsb n) (Binary.bodies m)=true <-> space n m.
  Proof. apply every. intro;apply N.leb_le. Qed.
  Lemma sound n xs : outcome n xs (examine n xs).
  Proof.
    unfold examine. destruct (Binary.decode xs) as [m|] eqn:E.
    - apply Binary.exact in E. destruct (seq.all _ _) eqn:K.
      + apply space_check in K. destruct (validate _) as [[is es]|] eqn:T.
        * apply exact in T; cbn [outcome]. auto.
        * cbn [outcome]. split;[exact E|]. split;[exact K|].
          intros is es H. apply exact in H. congruence.
      + cbn [outcome]. split;[exact E|]. intro S. apply space_check in S. congruence.
    - intros m H. apply Binary.exact in H. congruence.
  Qed.
  Theorem decides n xs v : examine n xs=v <-> outcome n xs v.
  Proof.
    split; [intro E;rewrite <-E;apply sound|]. unfold examine.
    destruct v as [|m|m|m is es];cbn [outcome].
    - intro H. destruct (Binary.decode xs) as [m|] eqn:E;[|reflexivity].
      exfalso; apply (H m),Binary.exact; exact E.
    - intros [E K]. apply Binary.exact in E. rewrite E.
      destruct (seq.all _ _) eqn:F;[exfalso;apply K,space_check;assumption|reflexivity].
    - intros [E [K T]]. apply Binary.exact in E. apply space_check in K. rewrite E,K.
      destruct (validate _) as [[is es]|] eqn:V;[|reflexivity].
      exfalso. apply (T is es),exact. exact V.
    - intros [E [K T]]. apply Binary.exact in E. apply space_check in K.
      apply exact in T. rewrite E,K,T. reflexivity.
  Qed.
End Mvp.
