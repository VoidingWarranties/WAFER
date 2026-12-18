;; A two-element vector in linear memory. The start function selects its
;; address. Indirect calls go through a table entry of type f64 -> f64.
(module
  (type $unary (func (param f64) (result f64)))
  (table 1 funcref)
  (memory (export "memory") 1 2)
  (data (i32.const 3) "\00\00\40\40\00\00\80\40") ;; 3.0f and 4.0f
  (global $base (mut i32) (i32.const 0))
  (func $start i32.const 3 global.set $base)
  (start $start)
  (func $square (type $unary) local.get 0 local.get 0 f64.mul)
  (elem (i32.const 0) $square)
  (func (export "length") (result f64)
    global.get $base
    f32.load align=1
    f64.promote_f32
    i32.const 0
    call_indirect (type $unary)
    global.get $base
    f32.load offset=4 align=1
    f64.promote_f32
    i32.const 0
    call_indirect (type $unary)
    f64.add
    f64.sqrt))
