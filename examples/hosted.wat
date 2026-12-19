;; SPDX-License-Identifier: Apache-2.0
;; The same import is callable directly and through the last occupied
;; table slot. Both segments use an imported constant as their offset.
(module
  (type $sig (func (param i32 f64 i64 f32) (result f64)))
  (import "env" "begin" (func $begin))
  (import "env" "echo" (func $echo (type $sig)))
  (import "env" "offset" (global $offset i32))
  (import "env" "memory" (memory 65536))
  (import "env" "table" (table 4294967295 funcref))
  (start $begin)
  (export "begin" (func $begin))
  (export "direct" (func $echo))
  (export "offset" (global $offset))
  (data (global.get $offset) "A?")
  (data (i32.const -1) "Z")
  (elem (global.get $offset) $echo)
  (func (export "last") (result i32) i32.const -1 i32.load8_u)
  (func (export "indirect") (param f64 i32) (result f64)
    i32.const -1 i32.load8_u
    local.get 0
    i64.const -1
    f32.const -0
    local.get 1
    call_indirect (type $sig))
  (func (export "trap")
    i32.const -1 i32.const 33 i32.store8
    call $begin
    unreachable))
