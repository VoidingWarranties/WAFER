#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Integrate one buffer and keep the routed trunk. Always use a new run folder.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
base=$(realpath "$1")
stamp=$(date -u +%Y%m%dT%H%M%SZ)
work="$root/runs/link-$stamp"
tag=rerun-$stamp
mkdir "$work"
export PDK_ROOT="${PDK_ROOT:-$root/pdk}" PDK=ihp-sg13cmos5l CI=true
chipdb=$(realpath "$base"/*-openroad-detailedrouting/*.odb)
typical=$(realpath "$PDK_ROOT/$PDK/libs.ref/sg13cmos5l_stdcell/lib/"*typ_1p20V_25C.lib)
image=ghcr.io/librelane/librelane@sha256:95c84e53d1859d0c2a1a766038679845b0cfd215d317785880c909d949818e07
run_link_step() {
  docker run --rm --network none --user "$(id -u):$(id -g)" -e HOME=/tmp \
    -v "$root:$root:ro" -v "$work:$work" -v "$base:$base:ro" \
    -v "$PDK_ROOT:$PDK_ROOT:ro" -w "$root" \
    -e BASE_DB="$chipdb" -e OUTPUT_DIR="$work" -e TYP_LIB="$typical" \
    --entrypoint openroad "$image" -threads 2 -exit -no_splash -no_init "$root/verify/$1"
}
run_link_step strengthen.tcl
python3 verify/pin-routes.py "$base" "$work"
run_link_step pin-routes.tcl
python3 verify/check-buffer.py "$base" "$work"
if [ "${2:-}" = "--edit-only" ]; then
  echo "Edited database and state in $work"
  exit 0
fi
source .venv/bin/activate
mkdir "$root/runs/$tag"
echo "Final results go to $root/runs/$tag"
python -m librelane --pdk-root "$PDK_ROOT" --docker-no-tty --dockerized \
  --manual-pdk --pdk-root "$PDK_ROOT" --pdk "$PDK" --jobs 6 --hide-progress-bar \
  --run-tag "$tag" --force-run-dir "$root/runs/$tag" --from OpenROAD.DetailedRouting \
  --with-initial-state "$work/initial-state.json" src/config_merged.json
