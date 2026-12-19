(* SPDX-License-Identifier: Apache-2.0 *)
(* CLI and pin transport for the two extracted services. The callbacks,
   memory, type selection and boot decisions are all in Gallina. *)
module S = Driver.Loader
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

let source label path =
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
    let size = in_channel_length channel in
    if size > 1 lsl 20 then failwith (label ^ " exceeds 1 MiB");
    bytes (really_input_string channel size))

type operation = Get of Z.t list | Call of Z.t list * Z.t list

let parse () =
  let trace = ref false in
  let measure = ref None in
  let pins () =
    if Stdlib.Option.is_some !measure then failwith "cannot combine pin options with --measure" in
  let pin_options = ref false in
  let select_pins () = pins (); pin_options := true in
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
  let rec options seed limit catalog = function
    | "--trace"::tail -> select_pins (); trace := true; options seed limit catalog tail
    | "--seed"::n::tail -> select_pins (); options (int_of_string n) limit catalog tail
    | "--limit"::n::tail -> select_pins (); options seed (int_of_string n) catalog tail
    | "--measure"::n::tail ->
      if Stdlib.Option.is_none Driver.measure then failwith "--measure requires sable-tree";
      if !pin_options || Stdlib.Option.is_some !measure then failwith "conflicting --measure";
      let fuel = Z.of_string n in
      if n="" || Z.sign fuel<0 || Z.numbits fuel>64 then failwith "invalid operation budget";
      measure := Some fuel;
      options seed limit catalog tail
    | ("--measure" | "--seed" | "--limit")::_ -> failwith "missing numeric argument"
    | "--catalog"::n::file::tail ->
      if Stdlib.Option.is_some catalog then failwith "duplicate catalog";
      let count = Z.of_string n in
      if n="" || Z.sign count<0 || Z.numbits count>32 then failwith "bad catalog count";
      options seed limit (Some (count, source "catalog" file)) tail
    | "--catalog"::_ -> failwith "expected --catalog COUNT FILE"
    | path::rest ->
      if seed<0 || seed>0xffffffff || limit<0 then failwith "bad seed or limit";
      if rest<>[] then pins ();
      (!measure, !trace, seed, limit, catalog, source "candidate" path, invocations [] rest)
    | [] ->
      let modes = if Stdlib.Option.is_some Driver.measure then "[--measure MAX_OPS] " else "" in
      failwith ("usage: " ^ Driver.name ^ " " ^ modes ^
        "[--trace] [--seed N] [--limit N] [--catalog COUNT FILE] FILE [--get NAME | --call NAME [BITS ...]] ...")
  in options 0 Driver.limit None (List.tl (Array.to_list Sys.argv))

let require why = function Some x -> x | None -> failwith why

(* The final event log uses the host's chronological order even for a
   trapping start. Each argument is printed with its exact scalar type. *)
let callback args =
  let scalar (tag,bits) =
    let name = match Z.to_int tag with
      | 127 -> "i32" | 126 -> "i64" | 125 -> "f32" | 124 -> "f64"
      | _ -> failwith "invalid scalar type" in
    Printf.sprintf "[\"%s\",\"0x%s\"]" name (Z.format "%x" bits)
  in
  Printf.printf "{\"event\":\"callback\",\"args\":[%s]}\n%!"
    (String.concat "," (List.map scalar args))

let measure fuel code catalog =
  let run = require "no measurement service" Driver.measure in
  match run code catalog fuel with
  | None -> print_endline "{\"event\":\"limit\"}"; exit 4
  | Some (count,words) ->
    let cycles = Z.(add (z 242) (mul (z 704) count)) in
    Printf.printf "{\"event\":\"measure\",\"moves\":%s,\"active\":%s,\"words\":["
      (Z.to_string count) (Z.to_string cycles);
    List.iteri (fun i x ->
      if i>0 then print_char ',';
      print_string (Z.to_string x)) words;
    print_endline "]}";
    exit 0

let main () =
  let fuel,trace,seed,limit,catalog,code,requests = parse () in
  Stdlib.Option.iter (fun f -> measure f code catalog) fuel;
  let state = ref (S.initial code catalog) in
  let previous = ref 0 in
  let phase kind tick =
    if trace then begin
      let n = Int64.to_int tick in
      Printf.printf "{\"event\":\"phase\",\"phase\":\"%s\",\"active\":%d,\"callbacks\":%d}\n%!"
        kind (n - !previous) (List.length (S.history !state));
      previous := n
    end
  in
  let pending = ref requests in
  let rec issue () =
    match !pending with
    | [] -> (0,0L)
    | Get name::tail ->
      let bits = require "unknown global" (S.fetch !state name) in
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
      phase "boot" data;
      let next,answer = require "replayed handoff" (S.prepare !state) in
      state := next;
      (Z.to_int answer, 0L)
    | 4 ->
      (if event=0 then begin
         if address<>0 then failwith "fault at publication";
         if S.current !state=S.Start then phase "start" data;
         state := require "premature publication" (S.publish !state);
         print_endline "{\"event\":\"publish\"}"
       end else begin
         phase "call" data;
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
  List.iter callback (S.history !state);
  let outcome,raw,reason,exit_code =
    if status=0 then ("complete",0,0,0)
    else if status = -11 then ("timeout",0,0,4)
    else if status >= 256 then begin
      let raw = status-256 in
      let why = Z.to_int (S.failure !state (z raw)) in
      let label = match S.current !state with
        | S.Start -> if raw=10 then "store" else if raw=9 then "stack" else "start-trap"
        | S.Boot | S.Aborted ->
          (match why with
           | 1 -> "malformed" | 2 -> "invalid" | 3 -> "unlinked" | 4 -> "segment"
           | 5 -> "workspace" | 6 -> "catalog" | 7 -> "capacity"
           | _ -> (match S.current !state,raw with
                   | S.Boot,10 -> "store" | S.Boot,9 -> "stack"
                   | _ -> "disagreement"))
        | S.Active -> "aborted" in
      (label,raw,why,3)
    end else failwith (Printf.sprintf "pin protocol %d" status)
  in
  Printf.printf
    "{\"event\":\"%s\",\"status\":%d,\"reason\":%d,\"clocks\":%d,\"boot\":%d,\"start\":%d,\"guest\":%d,\"stalls\":%d,\"records\":%d}\n%!"
    outcome raw reason total boot start guest waits records;
  exit exit_code

let () =
  try main () with exn ->
    Printf.eprintf "%s: %s\n%!" Driver.name (Printexc.to_string exn);
    exit 2
