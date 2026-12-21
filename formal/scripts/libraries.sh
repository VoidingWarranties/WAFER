#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Build only the upstream theories in the specification and compiler dependency cones.
set -euo pipefail
cd "$(dirname "$0")/../.."
deps=${WAFER_DEPS:-$PWD/build/rocq/deps}
jobs=${JOBS:-2}
coqc --version | grep 'version 8.18.0'
build() (
    cd "$deps/$1"
    local tree=$2 lib=$3
    shift 3
    find "$tree" -name '*.v' -type f | LC_ALL=C sort > proof.files
    coq_makefile -R "$tree" "$lib" -f proof.files -o proof.mk
    make -j"$jobs" -f proof.mk "$@"
)
case ${1:-all} in koika|all)
    build koika coq Koika coq/Frontend.vo coq/CompilerCorrectness/Correctness.vo
esac
case ${1:-all} in wasm|all)
    build wasm theories Wasm theories/opsem.vo theories/instantiation_spec.vo \
        theories/type_checker_reflects_typing.vo theories/instantiation_sound.vo theories/interp_instantiate_sound.vo \
        COQEXTRAFLAGS="-w -notation-overridden,-abstract-large-number,-extraction-reserved-identifier"
esac
