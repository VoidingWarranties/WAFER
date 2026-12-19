(* SPDX-License-Identifier: Apache-2.0 *)
(* Propose a shared graph for the guard. The same input numbering
   convention as the macro leaves unused slots below variable 643. *)
open GuardReference
open Printf

let table = Hashtbl.create 65536
let last = ref 642
let flip x = x lxor 1
let meet x y =
  if x = 0 then y else if y = 0 then x
  else if x = 1 || y = 1 || x = flip y then 1
  else if x = y then x else
    let key = (min x y, max x y) in
    match Hashtbl.find_opt table key with
    | Some z -> z
    | None ->
      incr last;
      let z = 2 * !last in
      Hashtbl.add table key z;
      printf "g %d %d %d\n" (fst key) (snd key) z;
      z

let () =
  let a = {Blast.k = (fun x -> if x then 0 else 1); flip; meet} in
  let wire i = if i < GuardLogic.inputs + GuardLogic.state then 2 * (i+2) else 1 in
  let lines = graph a wire in
  assert (List.length lines = GuardLogic.state + GuardLogic.outputs);
  List.iter (fun x -> printf "o %d\n" x) lines;
  eprintf "%d reference ANDs and %d observations\n" (Hashtbl.length table) (List.length lines)
