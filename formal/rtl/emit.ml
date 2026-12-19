(* SPDX-License-Identifier: Apache-2.0
   Untrusted pretty-printer for the output of Kôika's verified compiler.
   Each operator has its own explicitly sized wire. Equal right hand
   sides share a wire. An unsupported primitive stops generation. *)
open Circuit
open PrimTyped
open Printf

type node = (Processor.rule_id, reg, input,
             (Processor.rule_id, reg, input) rwdata) circuit

(* The extracted term is a DAG. Preserve sharing before interning
   structurally equal nodes that came from different rule branches. *)
module Memo = Hashtbl.Make(struct
  type t = node
  let equal a b = a == b
  let hash x = Hashtbl.hash_param 24 128 x
end)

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
  | Count -> "num_count" | Hits -> "num_hits" | Done0 -> "num_done"
  | Fault -> "num_fault" | Out -> "uo_out" | IO -> "uio_out" | OE -> "uio_oe"

let numeric_reg = function
  | NState | A | B | C | EA | EB | Sign | Subtract | Sticky | Count
  | Hits | Done0 | Fault -> true
  | _ -> false

let range n =
  if n < 1 then failwith "zero-width wire"
  else if n = 1 then "" else sprintf "[%d:0] " (n-1)

let const n bs =
  let digits = List.rev (vect_to_list n bs) in
  if List.length digits <> n then failwith "malformed vector";
  sprintf "%d'b%s" n
    (String.concat "" (List.map (fun b -> if b then "1" else "0") digits))

let comparison = function CLt -> "<" | CGt -> ">" | CLe -> "<=" | CGe -> ">="

let generate numeric =
  let print = printf in
  let line fmt = kprintf (fun s -> print "    %s\n" s) fmt in
  print "// SPDX-License-Identifier: Apache-2.0\n";
  print "// Generated from formal/rtl with Kôika. Edit the Coq definitions.\n";
  print "`default_nettype none\n";
  if numeric then (
    print "module wasm_numeric(input wire clk, reset, start, input wire [7:0] op,\n";
    line "input wire [63:0] x, y, output wire [63:0] result,";
    line "output wire done, output wire [1:0] fault);";
    line "wire rst_n = ~reset;";
    line "wire [6:0] state = start ? 7'd17 : 7'd0;";
    line "wire [63:0] data = x;"
  ) else (
    print "module tt_um_wasm1_sable(\n";
    line "input wire [7:0] ui_in, output wire [7:0] uo_out,";
    line "input wire [7:0] uio_in, output wire [7:0] uio_out, uio_oe,";
    line "input wire ena, clk, rst_n);";
    line "wire _unused = &{1'b0, ena, uio_in[7:2]};"
  );
  let state = if numeric then List.filter numeric_reg registers else Processor.fields in
  List.iter (fun r ->
    (* Preserve the binary phase representation for the state mapping. *)
    let attr = match r with NState | State -> "(* fsm_encoding = \"none\" *) " | _ -> "" in
    line "%sreg %s%s;" attr (range (width r)) (name r)) state;
  let nets = Hashtbl.create 4001 in
  let wire sz rhs =
    let key = (sz,rhs) in
    match Hashtbl.find_opt nets key with
    | Some id -> id
    | None ->
       let id = sprintf "w%d" (Hashtbl.length nets) in
       line "wire %s%s = %s;" (range sz) id rhs;
       Hashtbl.add nets key id; id
  in
  let rec bare = function
    | CAnnot (_,_,v) | CBundleRef (_,_,_,_,_,v) -> bare v
    | v -> v in
  (* A chain of equality tests on ONE selector with DISTINCT literal keys
     implements a total case. Keep the default explicit. Other tests retain
     the original priority. No synthesis-only parallel_case assertions. *)
  let casewire n sel rows default =
    let rows = List.filter (fun (_,x) -> x <> default) rows in
    if rows = [] then default else
    let key = n, "case " ^ sel ^ " " ^ default ^ " " ^
      String.concat " " (List.map (fun (k,x) -> k ^ ":" ^ x) rows) in
    match Hashtbl.find_opt nets key with
    | Some id -> id
    | None ->
        let id = sprintf "w%d" (Hashtbl.length nets) in
        line "reg %s%s;" (range n) id;
        line "always @* case (%s)" sel;
        List.iter (fun (k,x) -> line "    %s: %s = %s;" k id x) rows;
        line "    default: %s = %s;" id default;
        line "endcase";
        Hashtbl.add nets key id; id
  in
  (* Keep intentional truncations explicit for strict lint. The unused
     bits appear only under a constant-zero reduction and synthesize away. *)
  let slices = Hashtbl.create 64 and whole = Hashtbl.create 64 in
  let used s = Hashtbl.replace whole s (); s in
  let slice x n lo len =
    let flags = match Hashtbl.find_opt slices x with
      | Some a -> a
      | None -> let a = Array.make n false in Hashtbl.add slices x a; a
    in Array.fill flags lo len true
  in
  let memo = Memo.create 100003 in
  let rec visit (c : node) =
    match Memo.find_opt memo c with
    | Some result -> result
    | None ->
       let result = compute c in
       Memo.add memo c result;
       result
  and chain sel rows c =
    let stop () = sel,List.rev rows,c in
    match bare c with
    | CMux (_,p,a,b) ->
        (match bare p with
         | CBinop (EqBits (width,false),x,v) ->
             (match bare v with
              | CConst (n,bs) when n=width ->
                  let s = visit x in
                  let k = const n bs in
                  if (sel = "" || sel = s) && not (List.mem_assoc k rows)
                  then chain s ((k,a)::rows) b else stop ()
              | _ -> stop ())
         | _ -> stop ())
    | _ -> stop ()
  and compute c =
    match c with
    | CAnnot (_,_,v) | CBundleRef (_,_,_,_,_,v) -> visit v
    | CReadRegister r ->
        if observation r then failwith "feedback through an observation field";
        if numeric && not (numeric_reg r || List.mem r [Data;Y;Op;State]) then
          failwith ("unexpected numeric input " ^ name r);
        name r
    | CConst (n,v) -> wire n (const n v)
    | CExternal (port,a) when (match bare a with CConst (0,_) -> true | _ -> false) ->
       (match port with UI -> "ui_in" | UIO -> "uio_in" | RstN -> "rst_n" | Ena -> "ena")
    | CExternal _ -> failwith "foreign operation with an argument"
    | CMux (n,p,a,b) ->
        (match chain "" [] c with
         | sel,(_::_::_::_ as rows),d ->
             let arms = List.map (fun (k,v) -> k,used (visit v)) rows in
             let default = used (visit d) in
             casewire n (used sel) arms default
         | _ ->
             let sel = used (visit p) in let x = used (visit a) in let y = used (visit b) in
             if x = y then x else wire n (sprintf "%s ? %s : %s" sel x y))
    | CUnop (op,arg) ->
        let x = visit arg in
        (match op with
         | Not n -> wire n ("~" ^ used x)
         | Slice (n,lo,len) when lo + len <= n && len > 0 ->
             slice x n lo len;
             if n = len then x else
             if len = 1 then wire 1 (sprintf "%s[%d]" x lo)
             else wire len (sprintf "%s[%d:%d]" x (lo+len-1) lo)
         | _ -> failwith "unsupported unary operator or invalid slice")
    | CBinop (op,a,b) ->
        let x = used (visit a) in let y = used (visit b) in
        let binary n sym = wire n (sprintf "%s %s %s" x sym y) in
        (match op with
         | And n -> binary n "&" | Or n -> binary n "|" | Xor n -> binary n "^"
         | Plus n -> binary n "+" | Minus n -> binary n "-"
         | Concat (m,n) -> wire (m+n) (sprintf "{%s, %s}" x y)
         | EqBits (_,neg) -> binary 1 (if neg then "!=" else "==")
         | Compare (false,rel,_) -> binary 1 (comparison rel)
         | Compare (true,rel,_) ->
            wire 1 (sprintf "$signed(%s) %s $signed(%s)" x (comparison rel) y)
         | _ -> failwith "unsupported binary operator")
  in
  let next = List.map (fun r -> r,used (visit (Processor.output r))) state in
  if numeric then (
    let result = used (visit Processor.probe) in
    line "assign result = %s;" result;
    line "assign done = num_done;";
    line "assign fault = num_fault;"
  ) else
    List.iter (fun r ->
      let out = used (visit (Processor.output r)) in line "assign %s = %s;" (name r) out)
      [Out;IO;OE];
  let discarded = ref [] in
  Hashtbl.iter (fun x flags ->
    if x.[0] = 'w' && not (Hashtbl.mem whole x) then
      Array.iteri (fun i read ->
        if not read then discarded := sprintf "%s[%d]" x i :: !discarded) flags) slices;
  if !discarded <> [] then
    line "wire _unused_slices = &{1'b0, %s};"
      (String.concat ", " (List.sort String.compare !discarded));
  line "always @(posedge clk) begin";
  List.iter (fun (r,v) -> line "    %s <= %s;" (name r) v) next;
  line "end";
  print "endmodule\n`default_nettype wire\n"

let () =
  match Array.to_list Sys.argv with
  | [_] -> generate false
  | [_;"--numeric"] -> generate true
  | _ -> failwith "usage: emit [--numeric]"
