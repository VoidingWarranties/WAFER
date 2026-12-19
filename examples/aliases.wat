;; SPDX-License-Identifier: Apache-2.0
;; The first two names resolve to the same host address. The third is
;; initially equal in type and value but stays independent.
(module
  (import "env" "g" (global $left (mut i32)))
  (import "env" "g" (global $right (mut i32)))
  (import "env" "h" (global $other (mut i32)))
  (export "left" (global $left))
  (export "right" (global $right))
  (export "other" (global $other))
  (func $init global.get $left i32.const 1 i32.add global.set $right)
  (start $init)
  (func (export "next") (result i32)
    global.get $right i32.const 1 i32.add global.set $left
    global.get $right)
  (func (export "stop") (param i32)
    local.get 0 global.set $right unreachable)
  (func (export "read") (result i32) global.get $left))
