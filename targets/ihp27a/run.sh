#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Use a fresh output directory with the official Tiny Tapeout IHP 27a tools.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
# LibreLane resolves the files in info.yaml relative to this target's src/.
# Only the repository-wide RTL is authoritative.
(cd ../.. && sha256sum -c targets/ihp27a/SHA256SUMS)
cp ../../src/wafer.v src/wafer.v
tech=ihp-sg13cmos5l
ref=a329b99ef7e38e8c7953c06e2a02fb94bf67dbdd
pdk=e73adb4045731ddec21634146d536380057f6a26
export PDK="$tech" PDK_ROOT="${PDK_ROOT:-$root/pdk}" CI=true
image=ghcr.io/librelane/librelane:3.1.0rc1
digest=sha256:95c84e53d1859d0c2a1a766038679845b0cfd215d317785880c909d949818e07
if [ ! -d tt/.git ]; then
  git init -q tt
  git -C tt fetch --depth=1 https://github.com/TinyTapeout/tt-support-tools.git "$ref"
  git -C tt checkout -q --detach FETCH_HEAD
fi
test "$(git -C tt rev-parse HEAD)" = "$ref"
echo "73668d9694e6836a936560ef163a4d43ddbc7fe8fbbe4793d86405349626dfd9  tt/tech/$PDK/def/tt_block_4x2_pgvdd.def" | sha256sum -c -
if [ ! -e .venv/bin/activate ]; then
  uv venv --python 3.12 .venv
fi
if [ ! -e .ttenv/bin/activate ]; then
  uv venv --python 3.12 .ttenv
fi
uv pip install --python .venv/bin/python librelane==3.1.0rc1
uv pip install --python .ttenv/bin/python -r tt/requirements.txt
source .venv/bin/activate
mkdir -p "$PDK_ROOT" runs
ciel enable --pdk-family "$PDK" --pdk-root "$PDK_ROOT" "$pdk"
if ! docker image inspect "$image" >/dev/null 2>&1; then docker pull "$image"; fi
docker image inspect --format '{{json .RepoDigests}}' "$image" | grep -F "$digest"
(source .ttenv/bin/activate && python tt/tt_tool.py --create-user-config --pdk "$PDK")
if [ "${1:-}" = "--prepare-only" ]; then
  echo "Tools, PDK and Tiny Tapeout configuration are ready."
  exit 0
fi
tag="initial-$(date -u +%Y%m%dT%H%M%SZ)"
if [ "${1:-}" = "--from-checkpoint" ]; then
  python3 verify/restore.py checkpoint.tar.xz "runs/$tag"
  bash repair-link.sh "$root/runs/$tag"
  exit 0
fi
mkdir "runs/$tag"
echo "Initial layout before the required buffer repair goes to $root/runs/$tag"
# The search stopped at global routing before continuing in the same run.
python -m librelane --pdk-root "$PDK_ROOT" --docker-no-tty --dockerized \
  --manual-pdk --pdk-root "$PDK_ROOT" --pdk "$PDK" --jobs 6 --hide-progress-bar \
  --run-tag "$tag" --force-run-dir "$root/runs/$tag" --to OpenROAD.STAMidPNR-3 src/config_merged.json
python -m librelane --pdk-root "$PDK_ROOT" --docker-no-tty --dockerized \
  --manual-pdk --pdk-root "$PDK_ROOT" --pdk "$PDK" --jobs 6 --hide-progress-bar \
  --run-tag "$tag" --force-run-dir "$root/runs/$tag" --from OpenROAD.DetailedRouting src/config_merged.json

# This first layout has warnings on three pins of one net. Finish in a new directory.
bash repair-link.sh "$root/runs/$tag"
