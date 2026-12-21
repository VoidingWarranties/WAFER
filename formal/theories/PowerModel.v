(* SPDX-License-Identifier: Apache-2.0 *)
From WAFER Require Export SkyCells.
From WAFER Require Import PowerData.
Module PowerModel.
  Definition description := Format.Witness PowerData.bytes PowerData.extent
    PowerData.dictionary PowerData.signals PowerData.placements PowerData.indices.
  Definition circuit := Format.program SkyCells.lib description.
End PowerModel.
