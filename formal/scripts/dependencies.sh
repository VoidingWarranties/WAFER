#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Fetch only the pinned upstream trees. No global changes to a Coq installation.
set -euo pipefail
cd "$(dirname "$0")/../.."
root="${SABLE_DEPS:-$PWD/build/rocq/deps}"
mkdir -p "$root"
checkout() {
    local name=$1 repo=$2 ref=$3 rev=$4
    if [[ ! -d "$root/$name/.git" ]]; then
        git clone --quiet --depth 1 --branch "$ref" "https://github.com/$repo.git" "$root/$name"
    fi
    if [[ $(git -C "$root/$name" rev-parse HEAD) != "$rev" ]]; then
        git -C "$root/$name" fetch --depth 1 origin "$rev"
        git -C "$root/$name" checkout --detach --quiet "$rev"
    fi
    test "$(git -C "$root/$name" rev-parse HEAD)" = "$rev"
    local patch="$PWD/formal/patches/$name.patch"
    if [[ -s $patch ]]; then
        if git -C "$root/$name" diff --quiet HEAD --; then
            git -C "$root/$name" apply --unidiff-zero "$patch"
        fi
        local semantic=/dev/null induction=/dev/null
        if [[ $name == wasm ]]; then
            induction="$PWD/formal/patches/wasm-induction.patch"
            if git -C "$root/$name" diff --quiet HEAD -- theories/instantiation_properties.v; then
                git -C "$root/$name" apply --unidiff-zero "$induction"
            fi
            semantic="$PWD/formal/patches/wasm-mvp.patch"
            if git -C "$root/$name" diff --quiet HEAD -- theories/numerics.v theories/operations.v; then
                git -C "$root/$name" apply --unidiff-zero "$semantic"
            fi
        fi
        git -C "$root/$name" diff -U0 --binary --no-color --no-ext-diff HEAD -- | cmp - <(cat "$patch" "$induction" "$semantic")
    else
        git -C "$root/$name" diff --exit-code HEAD --
    fi
    printf '%s %s\n' "$name" "$rev"
}
checkout wasm WasmCert/WasmCert-Rocq v1.0 1fda06ea0d52caae1ece83af109b48a9838b3869
checkout koika mit-plv/koika master 8921e30434d9e351c49df84c9aa14e72b0456ad0
if [[ ${1:-} == gates ]]; then
    checkout cadical arminbiere/cadical rel-2.1.3 f13d74439a5b5c963ac5b02d05ce93a8098018b8
fi
