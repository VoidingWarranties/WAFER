(* SPDX-License-Identifier: Apache-2.0 *)
(* Untrusted hint generator. The kernel recomputes the whole geometry. *)
From WAFER Require Import DevicesFromMask SkyCells.
From Coq.extraction Require Import ExtrOcamlZBigInt ExtrOcamlNatInt
  ExtrOcamlString ExtrOCamlInt63 ExtrOCamlPArray.
Extraction Language OCaml.
(* Coq 8.18 adds the type parameter at the use site when inlining. *)
Extract Constant PArray.array "'a" => "Parray.t".
Extraction Inline PArray.array.
Extraction "masks.ml" GdsStream.scan GdsStream.at_name BlockFile.pack
  LeafGeometry.read LeafGeometry.valid LeafGeometry.conductors LeafGeometry.texts
  DevicesFromMask.devices DevicesFromMask.protection
  SkyCells.masters Spice.deck Spice.sections Spice.by_name Spice.decode.
