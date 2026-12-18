(module
  (func (export "fac") (param $n i64) (result i64)
    (local $p i64)
    i64.const 1
    local.set $p
    block $exit
      loop $again
        local.get $n
        i64.eqz
        br_if $exit
        local.get $n
        local.get $p
        i64.mul
        local.set $p
        local.get $n
        i64.const 1
        i64.sub
        local.set $n
        br $again
      end
    end
    local.get $p))
