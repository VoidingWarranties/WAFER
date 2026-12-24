# SPDX-License-Identifier: Apache-2.0
"""Exercise the site builder without a PDK or any network access."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from PIL import Image
import yaml

import build


class LayoutIndex(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        root = Path(scratch.name)
        self.inputs, self.output = root / "inputs", root / "site"
        self.targets = root / "targets"
        for slug, (_, pdk, _) in build.VERSIONS.items():
            target = self.targets / slug
            (target / "gds").mkdir(parents=True)
            info = (build.TARGETS / slug / "info.yaml").read_bytes()
            (target / "info.yaml").write_bytes(info)
            files = self.inputs / slug / "tt_submission"
            files.mkdir(parents=True)
            (files.parent / "info.yaml").write_bytes(info)
            (files / "pdk.json").write_text(json.dumps({"PDK": pdk}))
            (files / "commit_id.json").write_text('{"commit":"reviewed"}')
            Image.new("RGB", (16, 12)).save(files.parent / "gds_render.png")
            top = yaml.safe_load(info)["project"]["top_module"]
            for directory in (files, target / "gds"):
                (directory / f"{top}.gds").write_text(slug)
            (files / f"{top}.oas").write_bytes(b"%SEMI-OASIS\r\n" + slug.encode())
        self.enterContext(patch.object(build, "TARGETS", self.targets))

    def assemble(self):
        build.build(self.inputs, self.output, "reviewed")

    def test_every_target_has_its_own_viewer(self):
        self.assemble()
        index = (self.output / "index.html").read_text()
        self.assertEqual(index.count("<article "), len(build.VERSIONS))
        for slug, (name, pdk, process) in build.VERSIONS.items():
            page = self.output / slug
            self.assertIn(f'href="{slug}/"', index)
            self.assertIn(f'{slug}/preview.webp', index)
            self.assertIn(name, index)
            self.assertIn(process, index)
            self.assertIn(f'/reviewed/targets/{slug}/rocq', index)
            self.assertTrue((page / "preview.webp").is_file())
            self.assertEqual((page / "tinytapeout.gds").read_text(), slug)
            self.assertEqual((page / "tinytapeout.oas").read_bytes(), b"%SEMI-OASIS\r\n" + slug.encode())
            viewer = (page / "index.html").read_text()
            self.assertIn(f"set('pdk', '{pdk}')", viewer)
            self.assertIn(f"%2FWAFER%2F{slug}%2Ftinytapeout.oas", viewer)
        for name in ("tinytapeout.oas", "tinytapeout.gds", "gds_render.png"):
            self.assertEqual((self.output / name).read_bytes(),
                             (self.output / "sky27a" / name).read_bytes())

    def test_wrong_revision(self):
        with self.assertRaisesRegex(ValueError, "wrong commit"):
            build.build(self.inputs, self.output, "stale")

    def test_mixed_artifacts(self):
        files = self.inputs / "sky27a/tt_submission"
        for path, message in ((files / "pdk.json", "wrong process"),
                              (files.parent / "info.yaml", "wrong project metadata"),
                              (next(files.glob("*.gds")), "wrong GDS"),
                              (next(files.glob("*.oas")), "invalid OASIS")):
            with self.subTest(path=path):
                original = path.read_bytes()
                path.write_bytes(b'{"PDK":"other"}')
                with self.assertRaisesRegex(ValueError, message):
                    build.build_version("sky27a", self.inputs, self.output, "reviewed")
                path.write_bytes(original)

    def test_unlisted_target(self):
        (self.targets / "another").mkdir()
        (self.targets / "another/info.yaml").touch()
        with self.assertRaisesRegex(ValueError, "version list"):
            self.assemble()


if __name__ == "__main__":
    unittest.main()
