(* SPDX-License-Identifier: Apache-2.0 *)
(* CLI and pin transport for the extracted closed-module controller.
   Logical memory, type selection and boot decisions are all in Station. *)
module S = Runtime.Station
type service = int -> int -> int -> int64 -> int * int64
external drive : service -> int -> int -> int * (int * int * int * int * int * int)
  = "sable_drive"

let z = Z.of_int
let bytes s =
  let rec loop j acc =
    if j=0 then acc else loop (j-1) (z (Char.code s.[j-1])::acc)
  in loop (String.length s) []

let unhex s =
  let n = String.length s in
  if n mod 2 <> 0 then failwith "export name has an odd number of hex digits";
  String.init (n/2) (fun i ->
    Char.chr (int_of_string ("0x" ^ String.sub s (i*2) 2))) |> bytes

let source path =
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
    let size = in_channel_length channel in
    if size > 1 lsl 20 then failwith "candidate exceeds 1 MiB";
    bytes (really_input_string channel size))

type operation = Get of Z.t list | Call of Z.t list * Z.t list

let parse () =
  let rec invocations acc = function
    | [] -> List.rev acc
    | ("--get" | "--get-hex" as flag)::name::tail ->
      invocations (Get (if flag="--get" then bytes name else unhex name)::acc) tail
    | ("--call" | "--hex-name" as flag)::name::tail ->
      let rec values vs = function
        | [] | ("--call" | "--hex-name" | "--get" | "--get-hex")::_ as rest ->
          let key = if flag="--call" then bytes name else unhex name in
          invocations (Call (key, List.rev vs)::acc) rest
        | arg::rest ->
          let v = Z.of_string arg in
          if arg="" || Z.sign v < 0 || Z.numbits v > 64 then failwith "invalid raw argument";
          values (v::vs) rest
      in values [] tail
    | _ -> failwith "expected --call, --hex-name, --get or --get-hex"
  in
  let rec options seed limit = function
    | "--seed"::n::tail -> options (int_of_string n) limit tail
    | "--limit"::n::tail -> options seed (int_of_string n) tail
    | path::rest ->
      if seed<0 || seed>0xffffffff || limit<0 then failwith "bad seed or limit";
      (seed, limit, source path, invocations [] rest)
    | [] -> failwith "usage: sable-run [--seed N] [--limit N] FILE [--get NAME | --call NAME [BITS ...]] ..."
  in options 0 100_000_000 (List.tl (Array.to_list Sys.argv))

let require why = function Some x -> x | None -> failwith why

let main () =
  let seed,limit,code,requests = parse () in
  let state = ref (S.initial code) in
  let pending = ref requests in
  let rec issue () =
    match !pending with
    | [] -> (0,0L)
    | Get name::tail ->
      let bits = require "unknown global" (Runtime.GlobalRead.fetch !state name) in
      Printf.printf "{\"event\":\"get\",\"bits\":\"0x%s\"}\n%!" (Z.format "%x" bits);
      pending := tail;
      issue ()
    | Call (name,args)::tail ->
      state := require "unknown export or incorrect argument bits"
        (S.invoke !state name args);
      pending := tail;
      (1,0L)
  in
  let response tag event address data =
    match tag with
    | 0 | 1 | 2 ->
      let ((updated,fault),bits) = require "wrong memory bank"
        (S.access !state (z tag) (z (event land 255)) (event land 256 <> 0)
           (z address) (Z.of_int64_unsigned data)) in
      state := updated;
      (Bool.to_int fault, Z.to_int64_unsigned bits)
    | 3 ->
      let next,answer = require "replayed handoff" (S.prepare !state) in
      state := next;
      (Z.to_int answer, 0L)
    | 4 ->
      (if event=0 then begin
         if address<>0 then failwith "fault at publication";
         state := require "premature publication" (S.publish !state);
         print_endline "{\"event\":\"publish\"}"
       end else begin
         let next,answer = require "spurious completion" (S.returned !state (z address)) in
         state := next;
         let bits = match answer with
           | None -> "null"
           | Some x -> "\"0x" ^ Z.format "%x" x ^ "\"" in
         Printf.printf "{\"event\":\"return\",\"status\":%d,\"bits\":%s}\n%!" address bits;
         if address=10 then failwith "store fault during call"
       end);
      issue ()
    | _ -> failwith "unknown service"
  in
  let status,(total,boot,start,guest,waits,records) = drive response limit seed in
  let outcome,raw,reason,exit_code =
    if status=0 then ("complete",0,0,0)
    else if status = -11 then ("timeout",0,0,4)
    else if status >= 256 then begin
      let raw = status-256 in
      let why = Z.to_int (S.failure !state (z raw)) in
      let label = match !state with
        | S.Starting _ -> if raw=10 then "store" else if raw=9 then "stack" else "start-trap"
        | S.Loading _ | S.Aborted _ ->
          (match why with
           | 1 -> "malformed" | 2 -> "invalid" | 3 -> "unlinked" | 4 -> "segment"
           | 5 -> "workspace" | 7 -> "capacity"
           | _ -> (match !state,raw with
                   | S.Loading _,10 -> "store" | S.Loading _,9 -> "stack"
                   | _ -> "disagreement"))
        | _ -> "aborted" in
      (label,raw,why,3)
    end else failwith (Printf.sprintf "pin protocol %d" status)
  in
  Printf.printf
    "{\"event\":\"%s\",\"status\":%d,\"reason\":%d,\"clocks\":%d,\"boot\":%d,\"start\":%d,\"guest\":%d,\"stalls\":%d,\"records\":%d}\n%!"
    outcome raw reason total boot start guest waits records;
  exit exit_code

let () =
  try main () with exn ->
    Printf.eprintf "sable-run: %s\n%!" (Printexc.to_string exn);
    exit 2
