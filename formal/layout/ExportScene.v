(* SPDX-License-Identifier: Apache-2.0 *)
(* The forest search needs integer boxes in canonical order. It has no
   influence on the GDS decoding or cell transforms checked in Rocq. *)
From WAFER Require Import Assembly SkyCells.
From Coq.extraction Require Import ExtrOcamlZBigInt ExtrOcamlNatInt
  ExtrOcamlString ExtrOCamlInt63 ExtrOCamlPArray.
Extraction Language OCaml.
Extract Constant PArray.array "'a" => "Parray.t".
Extraction Inline PArray.array.
Extraction "layout.ml"
  BlockFile.pack GdsStream.scan GdsStream.checked GdsElement.run
  SkyCells.masters SkyCells.lib Spice.deck Spice.sections
  LeafSummary.views NetNames.build Assembly.initial Assembly.consume
  Assembly.ready Assembly.drawn Assembly.complete Assembly.scene
  Sites.full Pads.check NetNames.capacity.
