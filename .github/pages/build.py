#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Assemble one GitHub Pages site from the verified Tiny Tapeout artifacts."""
import argparse
import filecmp
import json
import os
from pathlib import Path
import shutil
from string import Template
from urllib.parse import urlencode

from PIL import Image
import yaml


HERE = Path(__file__).resolve().parent
TARGETS = HERE.parents[1] / "targets"
SITE = "https://jordanhorwich.com/WAFER"
REPO = "https://github.com/VoidingWarranties/WAFER"
# Directory, display name, expected submission PDK, process label.
VERSIONS = {
    "sky27a": ("SKY 27a", "sky130A", "SKY130A"),
    "ihp27a": ("IHP 27a", "ihp-sg13cmos5l", "SG13CMOS5L"),
}


def template(filename, **values):
    return Template((HERE / filename).read_text(encoding="utf-8")).substitute(values)


def build_version(slug, inputs, output, commit):
    name, pdk, process = VERSIONS[slug]
    target = TARGETS / slug
    source = inputs / slug
    submission = source / "tt_submission"
    project = yaml.safe_load((target / "info.yaml").read_bytes())["project"]
    top = project["top_module"]
    gds = submission / f"{top}.gds"
    oas = submission / f"{top}.oas"
    if json.loads((submission / "pdk.json").read_bytes())["PDK"] != pdk:
        raise ValueError(f"{slug}: wrong process")
    if commit and json.loads((submission / "commit_id.json").read_bytes())["commit"] != commit:
        raise ValueError(f"{slug}: wrong commit")
    if not filecmp.cmp(target / "info.yaml", source / "info.yaml", shallow=False):
        raise ValueError(f"{slug}: wrong project metadata")
    if not filecmp.cmp(target / "gds" / gds.name, gds, shallow=False):
        raise ValueError(f"{slug}: wrong GDS")
    with oas.open("rb") as stream:
        if stream.readline(14) != b"%SEMI-OASIS\r\n":
            raise ValueError(f"{slug}: invalid OASIS file")

    dest = output / slug
    dest.mkdir()
    shutil.copyfile(gds, dest / "tinytapeout.gds")
    shutil.copyfile(oas, dest / "tinytapeout.oas")
    shutil.copyfile(source / "gds_render.png", dest / "gds_render.png")
    with Image.open(dest / "gds_render.png") as render:
        preview = render.convert("RGB")
        preview.thumbnail((1120, 800), Image.Resampling.LANCZOS)
        preview.save(dest / "preview.webp", quality=90)

    model = f"{SITE}/{slug}/tinytapeout.oas"
    viewer = "https://gds-viewer.tinytapeout.com/?" + urlencode({"pdk": pdk, "model": model})
    (dest / "index.html").write_text(template(
        "viewer.html", name=name, pdk=pdk, fallback=viewer.replace("&", "&amp;")
    ), encoding="utf-8")
    cols, rows = map(int, project["tiles"].split("x"))
    return template("version.html", slug=slug, name=name, process=process,
                    tiles=f"{cols} × {rows}", mhz=f"{project['clock_hz'] / 1e6:g}",
                    source=f"{REPO}/tree/{commit or 'main'}/targets/{slug}")


def build(inputs, output, commit):
    targets = {path.parent.name for path in TARGETS.glob("*/info.yaml")}
    if targets != VERSIONS.keys():
        raise ValueError(f"check the Pages version list: {targets ^ VERSIONS.keys()}")
    output.mkdir(parents=True)
    cards = [build_version(slug, inputs, output, commit) for slug in VERSIONS]
    (output / "index.html").write_text(template(
        "index.html", versions="\n".join(cards), repo=REPO
    ), encoding="utf-8")
    shutil.copyfile(HERE / "style.css", output / "style.css")
    shutil.copyfile(HERE / "wafer.svg", output / "wafer.svg")
    # Keep links created by the original single-layout viewer working.
    for filename in ("tinytapeout.oas", "tinytapeout.gds", "gds_render.png"):
        shutil.copyfile(output / "sky27a" / filename, output / filename)
    print("Built layout index for", ", ".join(VERSIONS))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    build(args.inputs, args.output, os.environ.get("GITHUB_SHA"))
