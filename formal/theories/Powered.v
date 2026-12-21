(* SPDX-License-Identifier: Apache-2.0 *)
(* Interpretation of a structural powered macro. Port IDs 0 and 1 are
   ground and power. Clock 2 is structural and never a data source.
   D inputs and all three output buses are sampled before a rising edge. *)
From WAFER Require Export CellLogic.
From Coq Require Import List Bool.
Import ListNotations Aig Blast CellLogic.
Module Powered.
  Local Open Scope uint63_scope.
  Definition fixed (wire label:int) := Device Rising [] wire label.
  Definition inputs :=
    [fixed 1 0; fixed 3 1284; fixed 4 1282;
     fixed 5 1250; fixed 6 1252; fixed 7 1254; fixed 8 1256;
     fixed 9 1258; fixed 10 1260; fixed 11 1262; fixed 12 1264;
     fixed 13 1266; fixed 14 1268; fixed 15 1270; fixed 16 1272;
     fixed 17 1274; fixed 18 1276; fixed 19 1278; fixed 20 1280].
  Definition outputs : list int :=
    [37;38;39;40;41;42;43;44; 29;30;31;32;33;34;35;36; 21;22;23;24;25;26;27;28].
  Definition codes := map Cut.code Pins.slots.
  Record program := Program {
    capacity : int;
    cells : list device
  }.
  Definition dport table d :=
    match behavior d with
    | Rising => PArray.set table (slot d) (nth 1 (args d) 0)
    | _ => table
    end.
  Definition wiring p := fold_left dport (cells p) (PArray.make 1285 0).
  Definition endpoints p := map (PArray.get (wiring p)) codes ++ outputs.
  Definition address_ok d :=
    match behavior d with Rising => prior Cut.last (slot d) | _ => true end.
  Definition instructions p := inputs ++ cells p.
  Section Run.
    Context {T:Set} (a:Algebra T) (read:int -> T).
    Definition bench p :=
      fold_left (update a read) (instructions p) (PArray.make (capacity p) (k a false)).
    Definition run p := map (PArray.get (bench p)) (endpoints p).
  End Run.
  Definition evaluate base := run concrete (value base).
  Definition witness gs := run (algebra (Aig.index gs)) (@Some int).
  Definition check gs targets p :=
    forallb address_ok (instructions p) && Cut.compare (witness gs p) targets.

  Lemma simulate rho base gs :
    Valuation.wf rho -> sat rho gs -> agrees Cut.last rho base ->
    forall ds s b,
      forallb address_ok ds = true -> paired (represents rho) s b ->
      paired (represents rho)
        (fold_left (update (algebra (Aig.index gs)) Some) ds s)
        (fold_left (update concrete (value base)) ds b).
  Proof.
    intros W G A. pose proof (implements _ _ W G) as H.
    induction ds as [|d ds IH]; intros s b B R; [exact R|].
    cbn [forallb] in B. apply andb_true_iff in B as [D L].
    apply IH; [assumption|]. apply (edge_ok _ _ H); [exact R|].
    intros E. unfold address_ok in D. rewrite E in D.
    exact (reads_agree _ _ _ _ A D).
  Qed.
  Local Opaque endpoints instructions.
  Theorem faithful gs targets p : check gs targets p = true ->
    forall rho base, Valuation.wf rho -> sat rho gs -> agrees Cut.last rho base ->
      map (value rho) targets = evaluate base p.
  Proof.
    unfold check. rewrite andb_true_iff. intros [B C] rho base W S A.
    pose proof (implements _ _ W S) as H.
    pose proof (simulate _ _ _ W S A _ _ _ B
               (fresh _ (capacity p) _ _ (k_ok _ _ H false))) as L.
    unfold witness,run,bench in C. unfold evaluate,run,bench.
    exact (Cut.compare_ok _ _ _ (reads_ok _ _ _ (endpoints p) L) targets C).
  Qed.
End Powered.
