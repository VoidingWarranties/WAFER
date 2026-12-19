(* SPDX-License-Identifier: Apache-2.0 *)
open Layout
open Printf
open Input

let require what = function Some x -> x | None -> failwith what
let stream path = let xs,n = blocks path in BlockFile.pack xs n
let power dir =
  let contents,extent = file (Filename.concat dir "input.pnl.v") in
  let get = vector dir in
  Format.{raw=contents;size=extent;spans=get "dictionary";declarations=get "signals";
          instances=get "placements";schedule=get "indices"}

let certificates dir masters =
  let table = Hashtbl.create 160 in
  List.map (fun (m:Format.master) ->
    let key = name m.cellname in
    match Hashtbl.find_opt table key with
    | Some v -> v
    | None ->
      let v = vector dir (sprintf "cell%d" (Hashtbl.length table)) in
      Hashtbl.add table key v; v) masters

let draw t f main =
  let ingest state element =
    match Assembly.consume t state element with
    | None ->
      (match element with
       | GdsElement.Instance (cell,key,_,_,(x,y)) ->
         eprintf "rejected %s %s at %d,%d\n" (name cell) (name key) (int x) (int y)
       | _ -> eprintf "rejected routing element\n");
      None
    | some -> some in
  require "assemble" (GdsElement.run f ingest main (Assembly.initial t))

let output (p:Contact.piece) =
  let put x = output_binary_int stdout (int x) in
  let r = p.bounds in
  put r.left; put r.bottom; put r.right; put r.top;
  put p.low; put p.high; put p.owner; put p.terminal

let () =
  let chip = stream Sys.argv.(1) and pdk = stream Sys.argv.(2) in
  let raw,n = file Sys.argv.(3) in
  let defs = Spice.sections (Spice.deck raw n) in
  let names = List.tl SkyCells.masters in
  let data = certificates Sys.argv.(4) names in
  let refs,_ = require "PDK" (GdsStream.scan false pdk) in
  let views = require "library" (LeafSummary.views pdk refs defs names data) in
  let leaves,main = require "master identity" (GdsStream.checked chip pdk) in
  let t = require "power" (NetNames.build SkyCells.lib (power Sys.argv.(5)) leaves views) in
  eprintf "Parsing %d placed cells from %d masters\n%!" (int t.total) (List.length leaves);
  let s = draw t chip main in
  let p = s.pads in
  if not (Assembly.ready t leaves s) then begin
    eprintf "placements=%d die=%b grid=%b names=%b masters=%b pins=%b\n"
      (int s.sites.count) p.boundary (Sites.full s.sites.grid) (Assembly.complete t s.sites)
      (List.for_all (Assembly.drawn t s.sites) leaves)
      (Pads.check p.marks p.labels p.met4);
    failwith "incomplete GDS"
  end;
  let scene = Assembly.scene t s in
  eprintf "%d shapes, label space %d\n%!" (List.length scene) (int (NetNames.capacity t));
  List.iter output scene
