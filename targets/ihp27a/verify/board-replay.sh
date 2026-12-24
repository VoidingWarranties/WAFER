#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Replay all 31,233 clock edges using the IHP functional cell library.
set -euo pipefail
nl=$(realpath "$1")
out=$(realpath -m "$2")
rtl="${PDK_ROOT:-$PWD/pdk}/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell/verilog"
mkdir -p "$out"
test -s board/wafer.bin && test -s test/replay.v
iverilog -g2012 -DFUNCTIONAL -DSIM -s replay -o "$out/model" \
  "$rtl/sg13cmos5l_udp.v" "$rtl/sg13cmos5l_stdcell.v" "$nl" test/replay.v \
  > "$out/compile.log" 2>&1 || { tail -10 "$out/compile.log"; exit 1; }
vvp "$out/model" 2>&1 | tee "$out/replay.log"
grep -q 'PASS 31233 clock pin trace, all 172 Wasm 1.0 opcodes' "$out/replay.log"
