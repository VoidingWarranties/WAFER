(* SPDX-License-Identifier: Apache-2.0 *)
(* The only resident Wasm code for this path. Check the actual bytes,
   including both initialized data segments, under a one-entry catalog. *)
From WAFER Require Export HostModule TreeControl.
From Wasm Require Import datatypes operations typing opsem instantiation_spec instantiation_func.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations World WAFER.Display.Display.
Module TreeWasm.
  Local Open Scope N_scope.
  Definition binary:list N:=[
    0;97;115;109;1;0;0;0;1;10;2;96;1;127;1;127;96;0;1;127;
    2;15;1;5;119;97;102;101;114;5;115;116;111;114;101;0;0;3;2;1;
    1;5;4;1;1;1;1;7;11;1;7;112;114;101;112;97;114;101;0;1;
    10;29;1;27;1;1;127;3;64;32;0;32;0;45;0;128;2;16;0;106;
    45;0;0;34;0;13;0;11;65;0;11;11;214;1;2;0;65;0;11;105;
    2;2;4;6;8;10;12;14;16;18;20;22;24;26;28;30;96;96;96;96;
    2;2;2;2;32;32;32;32;32;32;32;32;34;34;36;36;2;2;96;96;
    96;96;44;44;2;2;48;48;96;96;52;52;54;54;56;56;2;2;60;60;
    2;2;64;64;52;52;68;70;2;2;2;2;0;0;0;0;0;0;0;0;
    0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;38;40;42;
    50;58;66;46;62;0;65;128;2;11;97;128;0;11;0;11;0;11;0;11;
    0;11;0;11;0;11;0;0;0;1;0;129;0;130;0;131;0;132;0;133;
    0;134;0;9;0;4;0;5;0;7;0;8;0;6;0;135;0;5;0;10;
    0;5;0;6;0;10;0;5;0;6;0;136;0;3;0;7;0;0;0;7;
    0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;
    0;0;0;0;0;0;0;12].
  Definition byte x:=match Byte.of_N x with Some b=>b|None=>Byte.x00 end.
  Definition imports:Claims.env:=
    [((map byte [119;97;102;101;114],map byte [115;116;111;114;101]),
       Claims.Function (Tf [T_i32] [T_i32]))].
  Definition install :=
    match Compact.predict imports Receipt.cap binary with
    | Compact.Prepared b is es _ =>HostModule.install binary imports b is es
    | _=>None end.
  Lemma installed g:install=Some g -> HostModule.ready g /\
    HostModule.code g=binary /\ HostModule.env g=imports.
  Proof.
    unfold install. destruct (Compact.predict _ _ _) as [|b is es us] eqn:E;[discriminate|].
    intro H. destruct (HostModule.admitted _ _ _ _ _ _ _ E H) as [R [C [K _]]].
    exact (conj R (conj C K)).
  Qed.
  Definition resident:=match install with Some _=>true|None=>false end.
  Lemma fits:resident=true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma grant:{g:HostModule.guest | install=Some g}.
  Proof.
    pose proof fits as H. unfold resident in H. destruct install as [g|].
    - now exists g.
    - discriminate.
  Defined.
  Definition guest:=proj1_sig grant.
  Theorem ready:HostModule.ready guest /\ HostModule.code guest=binary /\
    HostModule.env guest=imports.
  Proof. exact (installed _ (proj2_sig grant)). Qed.
  Definition start g:=HostImage.build (HostModule.pool g) (HostModule.file g)
    (HostModule.imports g) (HostModule.bindings g) 1%nat [].
  Definition initial:=start guest.
  Theorem model:IndexRam.models initial (image (HostModule.machine guest 1%nat [])).
  Proof.
    pose proof (proj1 ready) as H.
    exact (HostImage.exact _ _ _ _ _ _ _ _ (HostModule.typed _ H)
      (HostModule.objects _ H) (HostModule.initialized _ H)).
  Qed.
  Definition program:=IndexRam.program binary [].
  Definition load q:=RamPort.load program initial q.
  Definition octet a:=RamPort.gather initial a 1.
  Definition table k z:=
    (octet (256+k)=?TreeControl.instruction k) &&
    (octet (k+z)=?TreeControl.next k z).
  Definition indices:=map N.of_nat (seq 0 97).
  Definition replies:=map N.of_nat (seq 0 9).
  Definition pairs:=List.filter (fun p=>TreeControl.active (fst p) && TreeControl.small (fst p) (snd p))
    (list_prod indices replies).
  Lemma layout:forallb (fun p=>table (fst p) (snd p)) pairs=true.
  Proof. vm_compute. reflexivity. Qed.
  Import TreeControl.
  Lemma contained k z:active k=true -> small k z=true -> In (k,z) pairs.
  Proof.
    intros A B. apply filter_In. split;[|cbn [fst snd];now rewrite A,B].
    apply in_prod;apply in_map_iff.
    - exists (N.to_nat k). split;[apply N2Nat.id|]. apply in_seq.
      unfold active in A. rewrite orb_true_iff,andb_true_iff,N.leb_le,N.eqb_eq in A.
      unfold ret in A. lia.
    - exists (N.to_nat z). split;[apply N2Nat.id|]. apply in_seq.
      unfold small in B. destruct (k=?ret);apply N.leb_le in B;lia.
  Qed.
  Theorem fetch k z:active k=true -> small k z=true ->
    octet (256+k)=instruction k /\ octet (k+z)=next k z.
  Proof.
    intros A B. pose proof (proj1 (forallb_forall _ _) layout _ (contained _ _ A B)) as H.
    unfold table in H. cbn [fst snd] in H. now rewrite andb_true_iff,!N.eqb_eq in H.
  Qed.
End TreeWasm.
