#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Independent reproducer for the reviewed WasmCert v1.0 counterexamples.
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD/build/rocq/upstream"
mkdir -p "$root"
audit=$(mktemp -d "$root/replay.XXXXXXXX")
trap 'rm -rf -- "$audit"' EXIT
git -C build/rocq/deps/wasm archive HEAD theories | tar -xf - -C "$audit"
cp formal/theories/ModelExamples.v formal/model/Upstream.v "$audit"
git -C "$audit" init -q
git -C "$audit" apply --unidiff-zero "$PWD/formal/patches/wasm.patch"
cmp "$audit/theories/datatypes_properties.v" build/rocq/deps/wasm/theories/datatypes_properties.v
cd "$audit"
find theories -name '*.v' -type f | LC_ALL=C sort > proof.files
coq_makefile -R theories Wasm -f proof.files -o proof.mk
flags="-notation-overridden,-abstract-large-number,-extraction-reserved-identifier"
make -f proof.mk -j"${JOBS:-2}" COQEXTRAFLAGS="-w $flags" theories/operations.vo >"$root/build.log" 2>&1 || { tail -20 "$root/build.log"; exit 1; }
mkdir WAFER
mv ModelExamples.v Upstream.v WAFER
for file in ModelExamples Upstream; do
    coqc -q -w "$flags" -R theories Wasm -Q WAFER WAFER "WAFER/$file.v"
done
coqchk -bytecode-compiler yes -R theories Wasm -Q WAFER WAFER WAFER.Upstream >"$root/replay.log" 2>&1 || { tail -20 "$root/replay.log"; exit 1; }
tail -1 "$root/replay.log"
