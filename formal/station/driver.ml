(* SPDX-License-Identifier: Apache-2.0 *)
module Loader = Runtime.Runner
let name = "sable-run"
let limit = 100_000_000
let measure : (Z.t list -> (Z.t * Z.t list) option -> Z.t ->
               (Z.t * Z.t list) option) option = None
