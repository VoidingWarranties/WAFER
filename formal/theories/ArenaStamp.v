(* SPDX-License-Identifier: Apache-2.0 *)
(* Small input format for independently checking running times. The
   firmware matches TreeImage by kernel conversion in ArenaTrial. *)
From Sable Require Export ArenaInput.
From Coq Require Import List NArith ZArith PeanoNat Bool Lia Uint63.
From Coq Require PArray.
Import ListNotations.
Declare ML Module "sable_data.words".
Module ArenaStamp.
  Import ArenaWord.
  Local Open Scope N_scope.
  SableWords firmware "boot/prepare.rom".
  Fixpoint unpack (a:A.array int) k i xs:=match k with
    | O=>xs
    | S n=>let j:=(i-1)%uint63 in unpack a n j (natural (A.get a j)::xs) end.
  Definition blob (a:A.array int):=unpack a (num (A.length a)) (A.length a) [].
  Record sample:=Input {
    code:list N; imports:N; entries:list N;
    verdict:N; moves:N; width:int }.
  Definition test s:=ArenaInput.measure (width s) firmware
    (code s) (imports s) (entries s) (moves s).
  Definition timed s:=test s=true.
  Theorem verified xs:forallb test xs=true -> Forall timed xs.
  Proof. rewrite forallb_forall,Forall_forall. easy. Qed.
  Definition total xs:=fold_left (fun k s=>k + 242 + 704*moves s) xs 0.
  Example exact:test (Input [] 0 [] 2 12516 65536%uint63)=true.
  Proof. vm_compute. reflexivity. Qed.
  Example mutations:test (Input [] 0 [] 2 12515 65536%uint63)=false /\
    test (Input [] 0 [] 2 12517 65536%uint63)=false /\
    test (Input [] 0 [] 2 12516 22178%uint63)=false.
  Proof. vm_compute. now repeat split. Qed.
End ArenaStamp.
