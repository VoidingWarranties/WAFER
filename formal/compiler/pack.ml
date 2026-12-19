(* SPDX-License-Identifier: Apache-2.0 *)
(* A proposal only. Share identical subtrees and number each node
   after its children. Index zero always denotes the empty tree. *)
open TreeCode.Sapling

module Seen = Hashtbl.Make (struct
  type t = tree
  let equal x y = x == y
  let hash t = Hashtbl.hash_param 25 72 t
end)

let seen = Seen.create 32768
let nodes = Hashtbl.create 32768
let sizes = Array.make 65536 0
let data = Buffer.create 131072

let rec intern = function
  | T -> 0
  | P (x, y) as t ->
    match Seen.find_opt seen t with
    | Some i -> i
    | None ->
      let a = intern x in
      let b = intern y in
      let i = match Hashtbl.find_opt nodes (a,b) with
        | Some i -> i
        | None ->
          let i = Hashtbl.length nodes + 1 in
          if i >= 65536 then failwith "tree exceeds the reference capacity";
          Hashtbl.add nodes (a,b) i;
          sizes.(i) <- 1 + sizes.(a) + sizes.(b);
          Buffer.add_int32_le data (Int32.of_int a);
          Buffer.add_int32_le data (Int32.of_int b);
          i in
      Seen.add seen t i; i

let () =
  let last = intern TreeCode.TreeBoot.program in
  assert (last = Hashtbl.length nodes);
  let size = Buffer.length data in
  Printf.eprintf "%d pairs, %d distinct, %d bytes\n%!" sizes.(last) last size;
  output_string stdout (Buffer.contents data)
