(* SPDX-License-Identifier: Apache-2.0 *)
From Sable Require Import Processor.
(* Override the frontend's machine-int mapping for 64-bit literals. *)
From Coq.extraction Require Import ExtrOcamlZBigInt.
Extraction Language OCaml.
Extraction "circuit.ml" Processor.output Processor.probe registers width observation
  input_width Vect.vect_to_list.
