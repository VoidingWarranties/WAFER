(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Import Pins.
From Coq.extraction Require Import ExtrOcamlZBigInt.
Extraction Language OCaml.
Extraction "reference.ml" Pins.outputs Pins.next Pins.pads Pins.port Pins.qwire Pins.pad
  registers width observation input_width Vect.vect_to_list.
