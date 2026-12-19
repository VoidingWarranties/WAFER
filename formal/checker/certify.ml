(* SPDX-License-Identifier: Apache-2.0 *)
(* One isolated transaction per invocation. Reject truncated, oversized or
   concatenated requests. Negative OCaml ints are never used as naturals. *)
let bytes count =
  let data = really_input_string stdin count in
  let rec loop i acc =
    if i = 0 then acc
    else loop (i-1) (Z.of_int (Char.code data.[i-1]) :: acc)
  in loop count []

let main () =
  let header = really_input_string stdin 28 in
  let field i max =
    let x = Int32.to_int (String.get_int32_le header i) in
    if x < 0 || x > max then failwith "frame limit";
    x
  in
  let code = field 0 (1 lsl 20) in
  let count = field 4 ((1 lsl 20)/36) in
  let env = field 8 (1 lsl 20) in
  let halt = field 12 15 in
  let journal = field 16 (24 lsl 16) in
  let result = Z.of_int64 (String.get_int64_le header 20) in
  if Z.sign result < 0 then failwith "invalid loader result";
  let xs = bytes code in
  let ys = bytes env in
  let info = bytes 20 in
  let log = bytes journal in
  (match input_char stdin with
   | exception End_of_file -> ()
   | _ -> failwith "trailing bytes");
  let v = Monitor.CaptureLog.judge xs (Z.of_int count) ys
      (Z.of_int halt) result info log in
  print_endline (Z.to_string v)

let () =
  try main () with exn ->
    prerr_endline (Printexc.to_string exn);
    exit 2
