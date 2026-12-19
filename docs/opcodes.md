# WebAssembly 1.0 coverage

The board trace fetches exactly the 172 recognized bytes. [`BoardImage.routed`](../formal/theories/BoardImage.v#L59) checks the 31,233 output samples against the same GDS as [`BoardScope.release`](../formal/theories/BoardScope.v#L54). [`BoardScope.classified`](../formal/theories/BoardScope.v#L17) partitions the set into 11 control bytes and 161 primitive forms. [`Choice.precise`](../formal/theories/Choice.v#L82) covers all 256 possible first bytes. [`BoardImage.observed`](../formal/theories/BoardImage.v#L42) identifies the accepted write of 42 into value slot zero, the successful halt, four reset edges and the final trap.

The instruction proofs quantify over operands and machine state. [`Activation.progress`](../formal/theories/Activation.v#L31) uses the local rules under nested control contexts. [`Execution.progress`](../formal/theories/Execution.v#L23) lifts them through the call stack. [`NumericCatalog.retire`](../formal/theories/NumericCatalog.v#L54) connects a numeric table row to its WasmCert reduction. The board trace is one physical witness.

Run `make rocq-board` to rebuild the board certificate, check the theorem references and replay the proofs. The names in this guide are a reading aid. The kernel checks the opcodes and semantics in the linked declarations.

## Halt codes

Statuses 1–7 are Wasm traps. A valid guest on the specified standalone service can return, trap or exhaust a stack. [`BoardScope.admitted`](../formal/theories/BoardScope.v#L44) rules out 8 and 10 for completed invocations under that contract. An external service can signal a host trap or transport fault. Boot refusal has its own codes and occurs before guest execution.

| Status | Outcome | Proof |
|---:|---|---|
| 0 | Return | [`Leave.finish`](../formal/theories/Leave.v#L26) |
| 1 | Unreachable instruction | [`Pure.unreachable`](../formal/theories/Pure.v#L66) |
| 2 | Integer division or remainder by zero | [`DivControl.traps`](../formal/theories/DivControl.v#L81), [`DivSpec.division`](../formal/theories/DivSpec.v#L168) |
| 3 | Signed division overflow | [`DivSpec.overflow`](../formal/theories/DivSpec.v#L67), [`DivSpec.division`](../formal/theories/DivSpec.v#L168) |
| 4 | Invalid float truncation | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) |
| 5 | Memory bounds | [`MemoryInstruction.reject`](../formal/theories/MemoryInstruction.v#L25), [`LinearOp.load`](../formal/theories/LinearOp.v#L64), [`LinearOp.write`](../formal/theories/LinearOp.v#L82) |
| 6 | Absent table element | [`TableClock.check_index`](../formal/theories/TableClock.v#L21), [`TableClock.check_null`](../formal/theories/TableClock.v#L34), [`CallSite.indirect`](../formal/theories/CallSite.v#L75) |
| 7 | Signature mismatch | [`TableClock.check_type`](../formal/theories/TableClock.v#L44), [`CallSite.indirect`](../formal/theories/CallSite.v#L75) |
| 8 | Encoding fault on a bad image | [`Choice.forbidden`](../formal/theories/Choice.v#L119), [`BoardScope.admitted`](../formal/theories/BoardScope.v#L44) |
| 9 | Embedding capacity failure | [`Enter.enter`](../formal/theories/Enter.v#L45), [`Execution.progress`](../formal/theories/Execution.v#L23), [`GuestEffects.codes`](../formal/theories/GuestEffects.v#L48) |
| 10 | Bus fault or host refusal | [`PhysicalState.fault`](../formal/theories/PhysicalState.v#L88), [`GuardPort.failed`](../formal/theories/GuardPort.v#L82), [`External.answer`](../formal/theories/External.v#L124) |

## Instructions and delimiters

Each numeric bound counts clocks from issue through the arithmetic Finish state. Operand fetch, stack transfers and external waits are separate. See [the arithmetic table](../formal/theories/ArithmeticTable.v) for the WasmCert constructors, widths and signedness. Other rows use the timing rules in the [proof guide](../formal/README.md).

| Hex | Instruction | Local proof | Arithmetic clocks ≤ |
|---|---|---|---:|
| `00` | `unreachable` | [`Pure.unreachable`](../formal/theories/Pure.v#L66) | — |
| `01` | `nop` | [`Pure.nop`](../formal/theories/Pure.v#L72) | — |
| `02` | `block` | [`Opening.nest`](../formal/theories/Opening.v#L95) | — |
| `03` | `loop` | [`Opening.nest`](../formal/theories/Opening.v#L95) | — |
| `04` | `if` | [`Opening.test`](../formal/theories/Opening.v#L116) | — |
| `05` | `else` | [`Delimiter.progress`](../formal/theories/Delimiter.v#L55) | — |
| `0b` | `end` | [`Delimiter.progress`](../formal/theories/Delimiter.v#L55) | — |
| `0c` | `br` | [`Depth.direct`](../formal/theories/Depth.v#L71) | — |
| `0d` | `br_if` | [`Depth.conditional`](../formal/theories/Depth.v#L113) | — |
| `0e` | `br_table` | [`Depth.table`](../formal/theories/Depth.v#L142) | — |
| `0f` | `return` | [`Depth.return_now`](../formal/theories/Depth.v#L86) | — |
| `10` | `call` | [`CallSite.direct`](../formal/theories/CallSite.v#L54) | — |
| `11` | `call_indirect` | [`CallSite.indirect`](../formal/theories/CallSite.v#L75) | — |
| `1a` | `drop` | [`Pure.drop`](../formal/theories/Pure.v#L79) | — |
| `1b` | `select` | [`Pure.select`](../formal/theories/Pure.v#L88) | — |
| `20` | `local.get` | [`Access.local`](../formal/theories/Access.v#L33) | — |
| `21` | `local.set` | [`Access.assign`](../formal/theories/Access.v#L43) | — |
| `22` | `local.tee` | [`Access.assign`](../formal/theories/Access.v#L43) | — |
| `23` | `global.get` | [`Access.global`](../formal/theories/Access.v#L61) | — |
| `24` | `global.set` | [`Access.write`](../formal/theories/Access.v#L75) | — |
| `28` | `i32.load` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `29` | `i64.load` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `2a` | `f32.load` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `2b` | `f64.load` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `2c` | `i32.load8_s` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `2d` | `i32.load8_u` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `2e` | `i32.load16_s` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `2f` | `i32.load16_u` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `30` | `i64.load8_s` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `31` | `i64.load8_u` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `32` | `i64.load16_s` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `33` | `i64.load16_u` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `34` | `i64.load32_s` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `35` | `i64.load32_u` | [`LinearOp.load`](../formal/theories/LinearOp.v#L64) | — |
| `36` | `i32.store` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `37` | `i64.store` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `38` | `f32.store` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `39` | `f64.store` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `3a` | `i32.store8` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `3b` | `i32.store16` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `3c` | `i64.store8` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `3d` | `i64.store16` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `3e` | `i64.store32` | [`LinearOp.write`](../formal/theories/LinearOp.v#L82) | — |
| `3f` | `memory.size` | [`LinearOp.size`](../formal/theories/LinearOp.v#L40) | — |
| `40` | `memory.grow` | [`LinearOp.grow`](../formal/theories/LinearOp.v#L102) | — |
| `41` | `i32.const` | [`Pure.integer`](../formal/theories/Pure.v#L46) | — |
| `42` | `i64.const` | [`Pure.integer`](../formal/theories/Pure.v#L46) | — |
| `43` | `f32.const` | [`Pure.float`](../formal/theories/Pure.v#L56) | — |
| `44` | `f64.const` | [`Pure.float`](../formal/theories/Pure.v#L56) | — |
| `45` | `i32.eqz` | [`Bitwise.eqz`](../formal/theories/Bitwise.v#L64) | 2 |
| `46` | `i32.eq` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `47` | `i32.ne` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `48` | `i32.lt_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `49` | `i32.lt_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `4a` | `i32.gt_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `4b` | `i32.gt_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `4c` | `i32.le_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `4d` | `i32.le_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `4e` | `i32.ge_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `4f` | `i32.ge_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `50` | `i64.eqz` | [`Bitwise.eqz`](../formal/theories/Bitwise.v#L64) | 2 |
| `51` | `i64.eq` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `52` | `i64.ne` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `53` | `i64.lt_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `54` | `i64.lt_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `55` | `i64.gt_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `56` | `i64.gt_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `57` | `i64.le_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `58` | `i64.le_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `59` | `i64.ge_s` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `5a` | `i64.ge_u` | [`IntegerCompare.comparisons`](../formal/theories/IntegerCompare.v#L65) | 3 |
| `5b` | `f32.eq` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `5c` | `f32.ne` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `5d` | `f32.lt` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `5e` | `f32.gt` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `5f` | `f32.le` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `60` | `f32.ge` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `61` | `f64.eq` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `62` | `f64.ne` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `63` | `f64.lt` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `64` | `f64.gt` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `65` | `f64.le` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `66` | `f64.ge` | [`FloatCompare.relation`](../formal/theories/FloatCompare.v#L78) | 2 |
| `67` | `i32.clz` | [`CountClock.counting`](../formal/theories/CountClock.v#L152) | 35 |
| `68` | `i32.ctz` | [`CountClock.counting`](../formal/theories/CountClock.v#L152) | 35 |
| `69` | `i32.popcnt` | [`CountClock.counting`](../formal/theories/CountClock.v#L152) | 35 |
| `6a` | `i32.add` | [`IntegerAdd.arithmetic`](../formal/theories/IntegerAdd.v#L36) | 3 |
| `6b` | `i32.sub` | [`IntegerAdd.arithmetic`](../formal/theories/IntegerAdd.v#L36) | 3 |
| `6c` | `i32.mul` | [`Multiply.multiplication`](../formal/theories/Multiply.v#L119) | 34 |
| `6d` | `i32.div_s` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 38 |
| `6e` | `i32.div_u` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 38 |
| `6f` | `i32.rem_s` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 38 |
| `70` | `i32.rem_u` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 38 |
| `71` | `i32.and` | [`Bitwise.logic`](../formal/theories/Bitwise.v#L40) | 2 |
| `72` | `i32.or` | [`Bitwise.logic`](../formal/theories/Bitwise.v#L40) | 2 |
| `73` | `i32.xor` | [`Bitwise.logic`](../formal/theories/Bitwise.v#L40) | 2 |
| `74` | `i32.shl` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 34 |
| `75` | `i32.shr_s` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 34 |
| `76` | `i32.shr_u` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 34 |
| `77` | `i32.rotl` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 34 |
| `78` | `i32.rotr` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 34 |
| `79` | `i64.clz` | [`CountClock.counting`](../formal/theories/CountClock.v#L152) | 67 |
| `7a` | `i64.ctz` | [`CountClock.counting`](../formal/theories/CountClock.v#L152) | 67 |
| `7b` | `i64.popcnt` | [`CountClock.counting`](../formal/theories/CountClock.v#L152) | 67 |
| `7c` | `i64.add` | [`IntegerAdd.arithmetic`](../formal/theories/IntegerAdd.v#L36) | 3 |
| `7d` | `i64.sub` | [`IntegerAdd.arithmetic`](../formal/theories/IntegerAdd.v#L36) | 3 |
| `7e` | `i64.mul` | [`Multiply.multiplication`](../formal/theories/Multiply.v#L119) | 66 |
| `7f` | `i64.div_s` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 70 |
| `80` | `i64.div_u` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 70 |
| `81` | `i64.rem_s` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 70 |
| `82` | `i64.rem_u` | [`DivSpec.division`](../formal/theories/DivSpec.v#L168) | 70 |
| `83` | `i64.and` | [`Bitwise.logic`](../formal/theories/Bitwise.v#L40) | 2 |
| `84` | `i64.or` | [`Bitwise.logic`](../formal/theories/Bitwise.v#L40) | 2 |
| `85` | `i64.xor` | [`Bitwise.logic`](../formal/theories/Bitwise.v#L40) | 2 |
| `86` | `i64.shl` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 66 |
| `87` | `i64.shr_s` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 66 |
| `88` | `i64.shr_u` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 66 |
| `89` | `i64.rotl` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 66 |
| `8a` | `i64.rotr` | [`ShiftClock.shifting`](../formal/theories/ShiftClock.v#L130) | 66 |
| `8b` | `f32.abs` | [`FloatSign.absolute`](../formal/theories/FloatSign.v#L37) | 2 |
| `8c` | `f32.neg` | [`FloatSign.negate`](../formal/theories/FloatSign.v#L50) | 2 |
| `8d` | `f32.ceil` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `8e` | `f32.floor` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `8f` | `f32.trunc` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `90` | `f32.nearest` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `91` | `f32.sqrt` | [`FloatRoot.root`](../formal/theories/FloatRoot.v#L102) | 128 |
| `92` | `f32.add` | [`FloatAdd.arithmetic`](../formal/theories/FloatAdd.v#L104) | 195 |
| `93` | `f32.sub` | [`FloatAdd.arithmetic`](../formal/theories/FloatAdd.v#L104) | 195 |
| `94` | `f32.mul` | [`FloatMulDiv.arithmetic`](../formal/theories/FloatMulDiv.v#L120) | 257 |
| `95` | `f32.div` | [`FloatMulDiv.arithmetic`](../formal/theories/FloatMulDiv.v#L120) | 257 |
| `96` | `f32.min` | [`FloatMin.min_max`](../formal/theories/FloatMin.v#L70) | 2 |
| `97` | `f32.max` | [`FloatMin.min_max`](../formal/theories/FloatMin.v#L70) | 2 |
| `98` | `f32.copysign` | [`FloatSign.copysign`](../formal/theories/FloatSign.v#L62) | 2 |
| `99` | `f64.abs` | [`FloatSign.absolute`](../formal/theories/FloatSign.v#L37) | 2 |
| `9a` | `f64.neg` | [`FloatSign.negate`](../formal/theories/FloatSign.v#L50) | 2 |
| `9b` | `f64.ceil` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `9c` | `f64.floor` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `9d` | `f64.trunc` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `9e` | `f64.nearest` | [`IntegralOp.rounding`](../formal/theories/IntegralOp.v#L98) | 193 |
| `9f` | `f64.sqrt` | [`FloatRoot.root`](../formal/theories/FloatRoot.v#L102) | 128 |
| `a0` | `f64.add` | [`FloatAdd.arithmetic`](../formal/theories/FloatAdd.v#L104) | 195 |
| `a1` | `f64.sub` | [`FloatAdd.arithmetic`](../formal/theories/FloatAdd.v#L104) | 195 |
| `a2` | `f64.mul` | [`FloatMulDiv.arithmetic`](../formal/theories/FloatMulDiv.v#L120) | 257 |
| `a3` | `f64.div` | [`FloatMulDiv.arithmetic`](../formal/theories/FloatMulDiv.v#L120) | 257 |
| `a4` | `f64.min` | [`FloatMin.min_max`](../formal/theories/FloatMin.v#L70) | 2 |
| `a5` | `f64.max` | [`FloatMin.min_max`](../formal/theories/FloatMin.v#L70) | 2 |
| `a6` | `f64.copysign` | [`FloatSign.copysign`](../formal/theories/FloatSign.v#L62) | 2 |
| `a7` | `i32.wrap_i64` | [`WordConversion.wrap`](../formal/theories/WordConversion.v#L7) | 2 |
| `a8` | `i32.trunc_f32_s` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `a9` | `i32.trunc_f32_u` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `aa` | `i32.trunc_f64_s` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `ab` | `i32.trunc_f64_u` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `ac` | `i64.extend_i32_s` | [`WordConversion.extend_signed`](../formal/theories/WordConversion.v#L40) | 2 |
| `ad` | `i64.extend_i32_u` | [`WordConversion.extend_unsigned`](../formal/theories/WordConversion.v#L16) | 2 |
| `ae` | `i64.trunc_f32_s` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `af` | `i64.trunc_f32_u` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `b0` | `i64.trunc_f64_s` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `b1` | `i64.trunc_f64_u` | [`FloatTrunc.conversion`](../formal/theories/FloatTrunc.v#L58) | 66 |
| `b2` | `f32.convert_i32_s` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `b3` | `f32.convert_i32_u` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `b4` | `f32.convert_i64_s` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `b5` | `f32.convert_i64_u` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `b6` | `f32.demote_f64` | [`Resize.conversion`](../formal/theories/Resize.v#L81) | 130 |
| `b7` | `f64.convert_i32_s` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `b8` | `f64.convert_i32_u` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `b9` | `f64.convert_i64_s` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `ba` | `f64.convert_i64_u` | [`FromInteger.conversion`](../formal/theories/FromInteger.v#L121) | 131 |
| `bb` | `f64.promote_f32` | [`Resize.conversion`](../formal/theories/Resize.v#L81) | 130 |
| `bc` | `i32.reinterpret_f32` | [`WordConversion.reinterpret`](../formal/theories/WordConversion.v#L80) | 2 |
| `bd` | `i64.reinterpret_f64` | [`WordConversion.reinterpret`](../formal/theories/WordConversion.v#L80) | 2 |
| `be` | `f32.reinterpret_i32` | [`WordConversion.reinterpret`](../formal/theories/WordConversion.v#L80) | 2 |
| `bf` | `f64.reinterpret_i64` | [`WordConversion.reinterpret`](../formal/theories/WordConversion.v#L80) | 2 |
