(* SPDX-License-Identifier: Apache-2.0 *)
(* A view for the search procedure. The proof re-runs the extraction
   on the GDS, the catalog and the device deck, never on this trace. *)
open Printf
open Masks
open Input

let require msg = function None -> failwith msg | Some v -> v
let model = function
  | Spice.Nmos -> 'n' | Spice.Pmos -> 'p' | Spice.SpecialN -> 's'
  | Spice.Poly -> 'r' | Spice.Protection -> 'd'
let position l (x,y) = printf " %d %d %d" (int l) (int x) (int y)
let probe (p:DevicesFromMask.electrode) =
  position p.plane (p.region.left, p.region.bottom)
let emit_device (d:DevicesFromMask.physical) =
  printf "d %c %d %d" (model d.kind) (int d.w) (int d.l);
  probe d.plus; probe d.minus; Option.iter probe d.gate; print_newline ()
let emit_part (d:Spice.part) =
  let g = match d.sw.control with Switch.Mos (g,_) -> g | _ -> -1 in
  printf "s %c %d %d %d %d %d\n"
    (model d.model) (int d.wnm) (int d.lnm) d.sw.a d.sw.b g
let emit_metal (p:Contact.piece) =
  let r = p.bounds in
  printf "m %d %d %d %d %d %d\n" (int p.low) (int p.high)
    (int r.left) (int r.bottom) (int r.right) (int r.top)
let emit_label (l:LeafGeometry.label) =
  if int l.level = 67 || int l.level = 68 then begin
    printf "t %s" (name l.spelling);
    position (u (int l.level - 65)) l.xy;
    print_newline ()
  end

let dump f cells defs (m:Format.master) =
  let n = name m.cellname in
  let c = require n (GdsStream.at_name m.cellname cells) in
  let r = require n (LeafGeometry.read f c) in
  if not (LeafGeometry.valid r) then failwith ("Invalid geometry " ^ n);
  let sec = require n (Spice.by_name defs m) in
  let spec = require n (Spice.decode m sec) in
  printf "c %s %s\n" n (String.concat " " (List.map name spec.names));
  List.iter emit_part spec.design;
  List.iter emit_metal (LeafGeometry.conductors r);
  List.iter emit_label (LeafGeometry.texts r);
  List.iter emit_device (DevicesFromMask.devices r);
  print_endline "end"

let () =
  let blocks,n = blocks Sys.argv.(1) and deck,k = file Sys.argv.(2) in
  let f = BlockFile.pack blocks n in
  let cells,_ = require "GDS" (GdsStream.scan false f) in
  let defs = Spice.sections (Spice.deck deck k) in
  List.iter (dump f cells defs) (List.tl SkyCells.masters)
