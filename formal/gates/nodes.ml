(* SPDX-License-Identifier: Apache-2.0 *)
(* Propose a shared graph for evaluation. Every lookup is checked again
   in Rocq. No identity or normalization decision here is trusted. *)
open Reference
open Printf

let name = function
  | State -> "state" | Resume -> "resume" | LebReturn -> "leb_return"
  | Status -> "trap_code" | Op -> "op" | PC -> "pc" | Aux -> "aux"
  | Pages -> "pages" | MaxPages -> "max_pages" | SP -> "sp" | FP -> "fp"
  | CP -> "cp" | BP -> "bp" | Y -> "y" | Condition -> "condition"
  | Arity -> "arity" | Header -> "header" | Address -> "address" | Data -> "data"
  | Step -> "step" | HighGroup -> "high_group" | Groups -> "group_count"
  | NState -> "num_state" | A -> "num_a" | B -> "num_b" | C -> "num_c"
  | EA -> "num_ea" | EB -> "num_eb" | Sign -> "num_sign"
  | Subtract -> "num_subtract" | Sticky -> "num_sticky"
  | Count -> "num_count" | Hits -> "num_hits" | Done -> "num_done"
  | Fault -> "num_fault" | Out -> "uo_out" | IO -> "uio_out" | OE -> "uio_oe"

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

let input = function UI -> "ui_in" | UIO -> "uio_in" | RstN -> "rst_n" | Ena -> "ena"
let wire n w i = if w = 1 then n else sprintf "%s[%d]" n i
let () =
  let algebra = { Blast.k = (fun x -> if x then 0 else 1); flip; meet } in
  List.iter (fun i ->
    for j = 0 to input_width i - 1 do
      printf "p %s %d\n" (wire (input i) (input_width i) j) (Pins.pad i j)
    done) Pins.pads;
  List.iter (fun r ->
    let nodes = vect_to_list (width r) (Pins.next Fun.id algebra r) in
    List.iteri (fun j x ->
      printf "%s %s %d %d\n" (if observation r then "o" else "q")
         (wire (name r) (width r) j) (Pins.qwire r j) x) nodes
  ) registers;
  eprintf "%d shared AND nodes for the internal circuit\n" (Hashtbl.length table)
