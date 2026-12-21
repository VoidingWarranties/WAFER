(* SPDX-License-Identifier: Apache-2.0 *)
module Loader = Runtime.TreeRunner
let name = "wafer-tree"
let limit = 3_000_000_000
let measure = Some Loader.measure
