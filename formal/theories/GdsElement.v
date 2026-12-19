(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Export GdsStream.
From Coq Require Import List Bool ZArith.
Import ListNotations Format BlockFile GdsStream.
Module GdsElement.
  Local Open Scope uint63_scope.
  Definition bias := 4096.
  Definition signed v :=
    if v <? 2147483648 then v+bias else v+bias-4294967296.
  Definition point := (int*int)%type.
  Definition coordinate f i : point := (signed (u32 f i), signed (u32 f (i+4))).
  Definition in_range (xy:point) := (fst xy <? 524288) && (snd xy <? 524288).
  Fixpoint points f p n :=
    match n with O => [] | S m => coordinate f p :: points f (p+8) m end.
  Inductive element :=
    | Boundary (layer datatype:int) (vertices:list point)
    | Track (layer datatype width:int) (a b:point)
    | Label (layer purpose:int) (at_xy:point) (value:text)
    | Instance (master label:text) (mx my:bool) (at_xy:point).
  Definition finish f p (x:element) :=
    if marker f p 4352 then Some (p+4,x) else None.
  Definition polygon f p :=
    let q := p+16 in let n := length f q in
    if field f (p+4) 3330 && field f (p+10) 3586 &&
       (code f q =? 4099) && (44 <=? n) && (n land 7 =? 4)
    then
      let ps := points f (q+4) (Z.to_nat (to_Z (n >> 3))) in
      if forallb in_range ps
      then finish f (q+n) (Boundary (data f (p+4)) (data f (p+10)) ps) else None
    else None.
  Definition track f p :=
    let q := if number f (p+16) 8450 0 then p+22 else p+16 in
    let w := u32 f (q+4) in
    if field f (p+4) 3330 && field f (p+10) 3586 && record f q 3843 8 &&
       ((w =? 480) || (w =? 170)) && record f (q+8) 4099 20 then
      let a := coordinate f (q+12) in let b := coordinate f (q+20) in
      if in_range a && in_range b then
        finish f (q+28) (Track (data f (p+4)) (data f (p+10)) w a b)
      else None
    else None.
  Definition angle f p n :=
    record f p 7173 12 && (u16 f (p+4) =? 16896+n) &&
    (u16 f (p+6) =? 0) && (u32 f (p+8) =? 0).
  Definition label f p :=
    let q := if field f (p+16) 5889 then p+22 else p+16 in
    let a := q+18 in
    let r := if angle f a 90 || angle f a 180 then a+12 else a in
    let k := r+12 in
    if field f (p+4) 3330 && field f (p+10) 5634 &&
       (number f q 6657 0 || number f q 6657 32768) && record f (q+6) 6917 12 &&
       record f r 4099 12 && variable f k 6406 then
      let xy := coordinate f (r+4) in let name := string_at f k in
      if in_range xy && printable name
      then finish f (next f k) (Label (data f (p+4)) (data f (p+10)) xy name)
      else None
    else None.
  Definition instance f p :=
    let q := next f (p+4) in
    let mirror := data f q in let rotate := angle f (q+6) 180 in
    let xy := if rotate then q+18 else q+6 in let key := xy+18 in
    if variable f (p+4) 4614 && field f q 6657 &&
       ((mirror =? 0) || (mirror =? 32768)) &&
       record f xy 4099 12 && number f (xy+12) 11010 61 && variable f key 11270
    then let loc := coordinate f (xy+4) in
         let cell := string_at f (p+4) in let id := string_at f key in
      if in_range loc && printable cell && printable id
      then finish f (next f key) (Instance cell id rotate (xorb rotate (mirror =? 32768)) loc)
      else None
    else None.
  Definition read f p :=
    let t := code f p in
    if length f p =? 4 then
      if t =? 2048 then polygon f p else if t =? 2304 then track f p else
      if t =? 2560 then instance f p else if t =? 3072 then label f p else None
    else None.
  Section Read.
    Context {A:Type} (f:file) (consume:A -> element -> option A).
    Fixpoint traverse n stop p a :=
      match n with
      | O => None
      | S k =>
        if p =? stop then Some a else
        if p <? stop then
          match read f p with
          | Some (q,e) =>
            if (p <? q) && (q <=? stop) then
              match consume a e with
              | Some a' => traverse k stop q a'
              | None => None
              end
            else None
          | None => None
          end
        else None
      end.
    Definition run c (a:A) :=
      if length_ok c && (stop c <=? limit f) then
        traverse (S (Z.to_nat (to_Z ((stop c - content c) >> 5))))
                 (stop c-4) (content c) a
      else None.
    Inductive sequence : int -> A -> int -> A -> Prop :=
    | Parsed p a : sequence p a p a
    | ParsedMore p a q b e r d :
        read f p = Some (q,e) -> (p <? q) = true -> (q <=? r) = true ->
        consume a e = Some b -> sequence q b r d -> sequence p a r d.
    Theorem parse_complete c a d : run c a = Some d ->
      sequence (content c) a (stop c-4) d.
    Proof.
      unfold run. destruct (_ && _); [|discriminate].
      assert (H:forall n p x, traverse n (stop c-4) p x = Some d ->
                              sequence p x (stop c-4) d).
      { induction n as [|n IH]; intros p x T; [discriminate|].
        cbn [traverse] in T. destruct (p =? stop c-4) eqn:E.
        - apply Uint63.eqb_spec in E. subst p. injection T as ->. constructor.
        - destruct (p <? _) eqn:L; [|discriminate].
          destruct (read _ _) as [[q e]|] eqn:R; [|discriminate].
          destruct (_ && _) eqn:B; [|discriminate]. apply andb_true_iff in B.
          destruct (consume _ _) as [y|] eqn:C; [|discriminate].
          apply (ParsedMore _ _ q y e); tauto || now apply IH. }
      apply H.
    Qed.
  End Read.
End GdsElement.
