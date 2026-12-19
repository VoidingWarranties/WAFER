(* SPDX-License-Identifier: Apache-2.0 *)
(* Data loading for the untrusted search program. *)
let u = Uint63.of_int
let int x = Int64.to_int (Uint63.to_int64 x)
let name xs = String.of_seq (List.to_seq (List.map (fun x -> Char.chr (int x)) xs))

let bytes path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ic)
    (fun () -> really_input_string ic (in_channel_length ic))

let words data start len =
  let next j =
    let n = ref 0 in
    for k = 0 to 6 do
      let offset = j * 7 + k in
      if offset < len then
        n := !n lor (Char.code data.[start + offset] lsl (k * 8))
    done;
    u !n in
  Parray.of_array (Array.init ((len + 6) / 7) next) (u 0)

let blocks path =
  let data = bytes path and size = 7 * 16384 in
  let n = String.length data in
  List.init ((n + size - 1) / size)
    (fun i -> words data (i * size) (min size (n - i * size))), u n

let file path =
  let data = bytes path in
  words data 0 (String.length data), u (String.length data)

let vector dir label =
  let path = Filename.concat dir (label ^ ".bin") in
  let data = Bytes.of_string (bytes path) in
  if Bytes.length data mod 8 <> 0 then failwith ("incomplete " ^ path);
  Parray.of_array
    (Array.init (Bytes.length data / 8)
       (fun i -> Uint63.of_int64 (Bytes.get_int64_le data (i * 8)))) (u 0)
