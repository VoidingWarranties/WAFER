(* SPDX-License-Identifier: Apache-2.0 *)
(* Read a structured list, stopping just before end or else. A caller
   decides which delimiter is legal here. No depth cutoff independent
   of the size of the input is needed. *)
From Sable Require Export Blocks.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations Reader.
Import World Reader Consumption.
Module Expression.
  Local Open Scope N_scope.
  Module B:=Blocks.
  Definition code := (list basic_instruction * list B.entry)%type.
  Definition opener x :=
    if x=?2 then Some B.Block else if x=?3 then Some B.Loop else
    if x=?4 then Some B.If else None.
  Definition blocktype x :=
    if x=?64 then Some None else
    if x=?127 then Some (Some T_i32) else if x=?126 then Some (Some T_i64) else
    if x=?125 then Some (Some T_f32) else if x=?124 then Some (Some T_f64) else None.
  Definition delimiter x := (x=?11) || (x=?5).
  Definition stops z:=exists x b,byte z=Some (x,b) /\ delimiter x=true.
  Definition prepend op (ms:list B.entry) (tail:option (code*cursor)) :=
    match tail with
    | Some ((es,ns),z)=>Some ((op::es,ms++ns),z)
    | _=>None
    end.
  Definition arms (rec:read code) a k ty c :=
    match rec c with
    | None=>None
    | Some ((xs,bs),e)=>
      match byte e with
      | None=>None
      | Some (x,d)=>
        if x=?11 then prepend (B.build k ty xs) (B.position a d e::bs) (rec d)
        else if x=?5 then
          match k with
          | B.If=>
            match rec d with
            | Some ((ys,cs),z)=>
              match byte z with
              | Some (y,t)=>if y=?11 then
                prepend (BI_if (OpenLabel.tf ty) xs ys) (B.position a t d::bs++cs) (rec t)
                else None
              | _=>None end
            | _=>None end
          | _=>None end
        else None end
    end.
  Fixpoint read_list (fuel:nat) : read code :=
    match fuel with
    | O=>Reader.fail
    | S n=>fun a=>
      match byte a with
      | None=>None
      | Some (x,b)=>
        if delimiter x then Some (([],[]),a) else
        match opener x with
        | Some k=>
          match byte b with
          | Some (y,c)=>match blocktype y with
            | Some ty=>arms (read_list n) a k ty c
            | _=>None end
          | _=>None end
        | None=>match FlatCode.tail x b with
          | Some (op,c)=>prepend op [] (read_list n c)
          | _=>None end
        end end
    end.
  Definition expr : read code := fun a=>
    (let! xs:=read_list (length (rest a)) in let! _:=expect 11 in ret xs) a.
  Lemma kind x k : opener x=Some k -> x=B.tag k.
  Proof.
    unfold opener. repeat match goal with |- context [if ?x=? ?n then _ else _] =>
      destruct (N.eqb_spec x n);[intro V;inversion V;subst;reflexivity|] end;discriminate.
  Qed.
  Lemma type x t : blocktype x=Some t -> x=BlockStart.byte t.
  Proof.
    unfold blocktype. repeat match goal with |- context [if ?x=? ?n then _ else _] =>
      destruct (N.eqb_spec x n);[intro V;inversion V;subst;reflexivity|] end;discriminate.
  Qed.
  Definition correct (rec:read code) :=
    forall a es ms z,rec a=Some ((es,ms),z) -> B.body a es ms z /\ stops z.
  Lemma branches rec a k ty c es ms z :
    correct rec -> B.header a k ty c ->
    arms rec a k ty c=Some ((es,ms),z) -> B.body a es ms z /\ stops z.
  Proof.
    intros I H. unfold arms. destruct (rec c) as [[[xs bs] e]|] eqn:L;[|discriminate].
    destruct (byte e) as [[x d]|] eqn:E;[|discriminate].
    pose proof (proj1 (I _ _ _ _ L)) as C0.
    destruct (N.eqb_spec x 11);[subst x|].
    - unfold prepend. destruct (rec d) as [[[ts ns] u]|] eqn:K;[|discriminate].
      intro Q. inversion Q;subst. destruct (I _ _ _ _ K) as [M Y].
      split;[exact (B.single _ _ _ _ _ _ _ _ _ _ _ H C0 E M)|exact Y].
    - destruct (N.eqb_spec x 5);[subst x|discriminate]. destruct k;try discriminate.
      destruct (rec d) as [[[ys cs] r]|] eqn:J;[|discriminate].
      destruct (byte r) as [[y t]|] eqn:F;[|discriminate].
      destruct (N.eqb_spec y 11);[subst y|discriminate].
      unfold prepend. destruct (rec t) as [[[ts ns] u]|] eqn:K;[|discriminate].
      intro Q. inversion Q;subst. destruct (I _ _ _ _ K) as [M Y].
      cbn [app]. rewrite <-app_assoc. split;[|exact Y].
      exact (B.both _ _ _ _ _ _ _ _ _ _ _ _ _ _ H C0 E (proj1 (I _ _ _ _ J)) F M).
  Qed.

  Theorem sound fuel : correct (read_list fuel).
  Proof.
    induction fuel as [|n IH];intros a es ms z E;[discriminate|].
    cbn [read_list] in E. destruct (byte a) as [[x b]|] eqn:X;[|discriminate].
    destruct (delimiter x) eqn:Y.
    - inversion E;subst. split;[apply B.nil|now exists x,b].
    - destruct (opener x) as [k|] eqn:V.
      + destruct (byte b) as [[y c]|] eqn:U;[|discriminate].
        destruct (blocktype y) as [ty|] eqn:W0;[|discriminate].
        apply (branches _ a k ty c _ _ _ IH);[|exact E].
        exists b. rewrite <-(kind _ _ V),<-(type _ _ W0). now split.
      + destruct (FlatCode.tail x b) as [[op c]|] eqn:F0;[|discriminate].
        unfold prepend in E. destruct (read_list n c) as [[[ts bs] u]|] eqn:L;[|discriminate].
        inversion E;subst. destruct (IH _ _ _ _ L) as [T0 P0].
        split;[|exact P0]. apply (B.plain _ _ c);[|exact T0].
        apply FlatCode.sound. apply then_read. now exists x,b.
  Qed.
  Lemma opening k :
    delimiter (B.tag k)=false /\ opener (B.tag k)=Some k.
  Proof. destruct k;now split. Qed.
  Lemma value ty : blocktype (BlockStart.byte ty)=Some ty.
  Proof. destruct ty as [[]|];reflexivity. Qed.
  Lemma open_at a k ty c n :
    B.header a k ty c -> read_list (S n) a=arms (read_list n) a k ty c.
  Proof.
    intros [b [E F]]. cbn [read_list].
    now rewrite E,F,(proj1 (opening k)),(proj2 (opening k)),value.
  Qed.
  Lemma simple a op c n :
    Zones.flat a op c -> read_list (S n) a=prepend op [] (read_list n c).
  Proof.
    intro L. apply FlatCode.complete,then_read in L as [x [b [E F]]].
    destruct (FlatCode.excludes _ _ _ _ F) as [A [D [U [V Y]]]].
    cbn [read_list]. rewrite E. unfold delimiter,opener.
    now rewrite (proj2 (N.eqb_neq _ _) A),(proj2 (N.eqb_neq _ _) D),
      (proj2 (N.eqb_neq _ _) U),(proj2 (N.eqb_neq _ _) V),(proj2 (N.eqb_neq _ _) Y),F.
  Qed.

  Theorem complete a es ms z :
    B.body a es ms z -> stops z -> forall n, pc z<pc a+N.of_nat n ->
      read_list n a=Some ((es,ms),z).
  Proof.
    intro G. pose proof (B.between _ _ _ _ G) as D.
    induction G as [a|a op b es ms z X L I|a k ty c xs bs e d es ms z U L I E M J|
      a ty c xs bs e alt ys js last d es ms z U L I E M J F N K];
      intros R [|n] W;[lia| |lia| |lia| |lia|];rewrite Nat2N.inj_succ in W.
    - destruct R as [x [b [V Y]]]. cbn [read_list]. now rewrite V,Y.
    - pose proof (B.between _ _ _ _ L). pose proof (proj2 (B.flat _ _ _ X)). rewrite (simple _ _ _ n X).
      rewrite (I ltac:(lia) R n ltac:(lia)). reflexivity.
    - pose proof (proj2 (B.starts _ _ _ _ U)). pose proof (B.between _ _ _ _ L).
      pose proof (Zones.distance _ _ _ E). pose proof (B.between _ _ _ _ M).
      rewrite (open_at _ _ _ _ n U). unfold arms.
      rewrite (I ltac:(lia) (ex_intro _ 11 (ex_intro _ d (conj E eq_refl))) n ltac:(lia)).
      now rewrite E,(J ltac:(lia) R n ltac:(lia)).
    - pose proof (proj2 (B.starts _ _ _ _ U)). pose proof (B.between _ _ _ _ L).
      pose proof (Zones.distance _ _ _ E). pose proof (B.between _ _ _ _ M).
      pose proof (Zones.distance _ _ _ F). pose proof (B.between _ _ _ _ N).
      rewrite (open_at _ _ _ _ n U). unfold arms.
      rewrite (I ltac:(lia) (ex_intro _ 5 (ex_intro _ alt (conj E eq_refl))) n ltac:(lia)).
      rewrite E,(J ltac:(lia) (ex_intro _ 11 (ex_intro _ d (conj F eq_refl))) n ltac:(lia)).
      rewrite F,(K ltac:(lia) R n ltac:(lia)). cbn [prepend app]. now rewrite app_assoc.
  Qed.
  Theorem decoded a es ms d :
    expr a=Some ((es,ms),d) <-> exists z,B.body a es ms z /\ byte z=Some (11,d).
  Proof.
    unfold expr. rewrite then_read. split.
    - intros [[xs bs] [z [E V]]]. apply then_read in V as [[] [u [Y K]]].
      inversion K;subst. exists z. split;[exact (proj1 (sound _ _ _ _ _ E))|now apply exact_byte].
    - intros [z [G E]]. exists (es,ms),z. split.
      + apply complete;[exact G|exists 11,d;now split|].
        pose proof (sizes _ _ (B.span _ _ _ _ G)).
        destruct (octet _ _ _ E) as [L [D _]]. pose proof (sizes _ _ L). lia.
      + apply then_read. exists tt,d. split;[now apply exact_byte|reflexivity].
  Qed.
  Lemma advances : Reader.advances expr.
  Proof.
    intros a [es ms] d E. apply decoded in E as [z [G H]].
    exact (compose _ _ _ (B.span _ _ _ _ G) (byte_ok _ _ _ H)).
  Qed.
End Expression.
