# SPDX-License-Identifier: Apache-2.0
"""The lightweight evidence check must reject stale inputs and truncated logs."""
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import compare_gds
from targets.sky27a.rocq import bundle, evidence as review


class ReleaseEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        index = review.read(review.HERE / review.INDEX)
        cls.source = index["sources"]
        cls.release = index["release"]
        cls.reports = {}
        cls.sat = {}
        with tarfile.open(review.HERE / review.ARCHIVE, "r|xz") as archive:
            for item in archive:
                if item.isfile() and item.size <= 8*1024**2 and item.name.startswith("tests/"):
                    cls.reports[item.name] = archive.extractfile(item).read()
                if item.name == "assumptions/candidate.log":
                    cls.candidate_audit = archive.extractfile(item).read()
                if item.name.startswith("sat/"):
                    cls.sat[item.name] = archive.extractfile(item).read()

    def test_wrong_sat_input(self):
        bad = self.sat.copy()
        key = "sat/protocol.log"
        source = b"src/sable.v" if self.release == review.HISTORICAL else b"src/wafer.v"
        bad[key] = bad[key].replace(source, b"src/other.v")
        with self.assertRaisesRegex(ValueError, "wrong SAT inputs for protocol"):
            review.rtl_checks(bad, self.release)

    def test_lost_assertion(self):
        bad = self.sat.copy()
        key = "sat/fast_numeric.log"
        bad[key] = bad[key].replace(b"Import proof for assert:", b"", 1)
        with self.assertRaisesRegex(ValueError, "missing SAT assertions for fast_numeric"):
            review.rtl_checks(bad, self.release)

    def test_repeated_mutation(self):
        bad = self.sat.copy()
        key = "sat/mutations.log"
        rows = bad[key].splitlines()
        rows[0] = rows[1]
        bad[key] = b"\n".join(rows)
        with self.assertRaisesRegex(ValueError, "duplicate RTL mutation"):
            review.rtl_checks(bad, self.release)

    def test_rtl_stamp(self):
        stale = self.source.copy()
        stale["src/wafer.v"] = "0" * 64
        with self.assertRaisesRegex(ValueError, r"src/wafer\.v"):
            review.verify_inputs(stale)

    def test_relocated_design_inputs(self):
        manifest = review.read(bundle.MANIFEST)
        source = bundle.source
        with tempfile.TemporaryDirectory() as tmp:
            stale = Path(tmp) / "stale"
            for name in (*bundle.DESIGN, "src/wafer.v"):
                with self.subTest(name=name):
                    stale.write_bytes(source(name).read_bytes() + b"\n")
                    with patch.object(bundle, "source", lambda p: stale if p == name else source(p)):
                        with self.assertRaisesRegex(ValueError, "changed design input"):
                            bundle.verify_design(manifest)

    def test_relocation_cannot_override_rtl(self):
        if "info.yaml" not in self.source:
            self.skipTest("pre-move inventory only")
        relocation = review.read(review.RELOCATION)
        relocation["tools"]["src/wafer.v"] = "0" * 64
        with patch.object(review, "read", return_value=relocation):
            with self.assertRaisesRegex(ValueError, "unexpected release tool"):
                review.verify_inputs(self.source)

    def test_damaged_route(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "route.zip"
            path.write_bytes(b"truncated")
            with patch.object(bundle, "ARCHIVE", path):
                with self.assertRaisesRegex(ValueError, "wrong route archive"):
                    bundle.extract(review.read(bundle.MANIFEST), full=True)

    def test_split_cannot_change_original_file_hashes(self):
        if "info.yaml" not in self.source:
            self.skipTest("pre-move inventory only")
        expected = {str(review.MOVED.get(k, k)): v for k, v in self.source.items()}
        route = review.read(bundle.MANIFEST)
        for name in (*bundle.submission_files(route["top"]), "tt_submission/pdk.json"):
            with self.subTest(name=name):
                hashes = {**route["files"], name: "0" * 64}
                with self.assertRaisesRegex(ValueError, "changed original route manifest"):
                    review.split_route(expected.copy(), dict(route, files=hashes), route["archive"])

    def test_split_round_trip_and_stale_views(self):
        # Exercise the maintainer's writer on a tiny package. Never mutate the release.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            archive = root / "route.zip"
            out = root / "build"
            with patch.multiple(bundle, SKY=root, HERE=root, ARCHIVE=archive, OUT=out):
                external = bundle.submission_files(bundle.TOP)
                files = {name: name.encode() for name in external}
                files["reports/signoff.txt"] = b"test report"
                meta = dict(format=2, top=bundle.TOP, files=bundle.write_package(files),
                            archive=bundle.digest(archive))
                with zipfile.ZipFile(archive) as z:
                    self.assertEqual(z.namelist(), ["reports/signoff.txt"])
                bundle.extract(meta, full=False)
                for name in bundle.proof_files(meta):
                    self.assertEqual((out / name).read_bytes(), files[name])
                for name, path in external.items():
                    with self.subTest(name=name):
                        path.write_bytes(b"changed")
                        with self.assertRaisesRegex(ValueError, "changed submission"):
                            bundle.extract(meta, full=False)
                        path.unlink()
                        with self.assertRaisesRegex(ValueError, "missing or unsafe submission"):
                            bundle.extract(meta, full=False)
                        path.write_bytes(files[name])
                with zipfile.ZipFile(archive, "a") as z:
                    z.writestr(bundle.GDS, files[bundle.GDS])
                meta["archive"] = bundle.digest(archive)
                with self.assertRaisesRegex(ValueError, "duplicate member"):
                    bundle.verify_package(meta)

    def test_custom_submission_requires_all_views_and_exact_copies(self):
        with tempfile.TemporaryDirectory() as tmp:
            packaged = Path(tmp) / "packaged"
            actual = Path(tmp) / "submission"
            for folder in (packaged, actual):
                folder.mkdir()
                for name in compare_gds.EXPECTED:
                    (folder / name).write_bytes(b"original")
            for name in sorted(compare_gds.EXPECTED):
                with self.subTest(name=name):
                    path = actual / name
                    path.unlink()
                    with self.assertRaisesRegex(ValueError, "missing layout"):
                        compare_gds.compare(actual, packaged, custom=True)
                    if path.suffix != ".oas":
                        path.write_bytes(b"changed")
                        with self.assertRaisesRegex(ValueError, "Different: " + name):
                            compare_gds.compare(actual, packaged, custom=True)
                    path.write_bytes(b"original")

    def test_archive_requires_its_own_sat_paths(self):
        if self.release != review.HISTORICAL:
            self.skipTest("pre-rename archive only")
        with self.assertRaisesRegex(ValueError, "wrong SAT inputs for protocol"):
            review.rtl_checks(self.sat)
        renamed = {k: v.replace(b"src/sable.v", b"src/wafer.v") for k, v in self.sat.items()}
        self.assertEqual(review.rtl_checks(renamed), review.rtl_checks(self.sat, self.release))

    def test_omitted_board(self):
        if not Path(".git").exists():
            self.skipTest("requires a Git inventory")
        stale = self.source.copy()
        del stale["board/wafer.bin"]
        with self.assertRaisesRegex(ValueError, r"board/wafer\.bin"):
            review.verify_inputs(stale)

    def invalid(self, member, data, issue):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "negative.tar.xz"
            with tarfile.open(path, "w:xz", preset=0) as f:
                header = tarfile.TarInfo(member)
                header.size = len(data)
                f.addfile(header, BytesIO(data))
            with self.assertRaisesRegex(ValueError, issue):
                review.verify_logs(path)

    def test_no_declarations(self):
        self.invalid("replay/wafer.log", review.SUCCESS + b"\n", "incomplete replay")

    def test_unfinished(self):
        self.invalid("replay/wafer.log", b"  checking cst:WAFER.ReleaseProof.ReleaseProof.wafer\n",
                     "incomplete replay")

    def test_unexpected_path(self):
        self.invalid("../escape", b"example", "unrecognized entry")

    def test_omitted_measurement(self):
        bad = self.reports.copy()
        key = "tests/indexed.jsonl"
        bad[key] = bad[key].split(b"\n", 1)[1]
        with self.assertRaisesRegex(ValueError, "extracted controller"):
            review.reports(bad)

    def test_unassigned_opcode(self):
        bad = self.reports.copy()
        data = json.loads(bad["tests/direct.json"])
        data["opcodes"][-1] = 0xc0
        bad["tests/direct.json"] = review.encode(data)
        with self.assertRaisesRegex(ValueError, "opcode coverage"):
            review.reports(bad)

    def test_one_gate_cycle(self):
        bad = self.reports.copy()
        data = json.loads(bad["tests/tree-gates.json"])
        data["clocks"] += 1
        bad["tests/tree-gates.json"] = review.encode(data)
        with self.assertRaisesRegex(ValueError, "RTL and gate reports differ"):
            review.reports(bad)

    def test_addition_result(self):
        bad = self.reports.copy()
        record = json.loads(bad["tests/candidate.json"])
        record["calls"][0]["value"] ^= 1
        bad["tests/candidate.json"] = review.encode(record)
        with self.assertRaisesRegex(ValueError, "unexpected pilot outcome"):
            review.addition(bad)

    def test_different_binary_in_statement(self):
        bad = self.reports.copy()
        proof = bad["tests/Candidate.v"].replace(b"[0;97;", b"[1;97;", 1)
        record = json.loads(bad["tests/candidate.json"])
        record["theorem_sha256"] = review.digest(proof)
        bad["tests/Candidate.v"] = proof
        bad["tests/candidate.json"] = review.encode(record)
        with self.assertRaisesRegex(ValueError, "different pilot theorem"):
            review.addition(bad)

    def test_unreviewed_primitive(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "extra.log"
            log.write_bytes(self.candidate_audit + b"\nmod_spec\n"
                            b"  : forall x y : int, to_Z (x mod y) = (to_Z x mod to_Z y)%Z\n")
            cmd = [sys.executable, "formal/scripts/assumptions.py",
                   "formal/corpus/assumptions.txt", str(log), "6"]
            run = subprocess.run(cmd, capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("review required for changed assumptions ['mod_spec']", run.stderr)


if __name__ == "__main__":
    unittest.main()
