# SPDX-License-Identifier: Apache-2.0
"""Negative checks of the archived IHP proof record without running Rocq."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import evidence
import replay


class EvidenceTests(TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.logs = evidence.read_archive(evidence.HERE)
        cls.inputs = evidence.inputs()

    def reject(self, key, data, reason):
        with patch.object(evidence, "inputs", return_value=self.inputs):
            with self.assertRaisesRegex(ValueError, reason):
                evidence.validate(self.logs | {key: data})

    def test_shared_contract_and_assumption_lists(self):
        # Stage against the actual checkout. Neither the contract nor any
        # of the assumption inventories should change with the technology.
        with TemporaryDirectory() as directory:
            work = Path(directory)
            replay.prepare(work)
            files = {name for name, _ in evidence.ASSUMPTIONS.values()}
            files.update(("scripts/assumptions.py", "theories/WAFERRelease.v",
                          "theories/WAFERProof.v", "theories/HostedSystem.v"))
            for name in files:
                with self.subTest(path=name):
                    self.assertEqual(replay.sha(work / "formal" / name),
                                     self.inputs["formal/" + name])
            self.assertEqual(replay.sha(work / "formal/theories/IhpRelease.v"),
                             replay.sha(replay.HERE / "port/theories/IhpRelease.v"))

    def test_stale_proof(self):
        for name in (evidence.GDS, evidence.GL, "src/wafer.v", "formal/theories/WAFERRelease.v"):
            with self.subTest(path=name):
                changed = self.inputs | {str(name): "0" * 64}
                self.reject("inputs.json", evidence.encode(changed), "rebuild IHP")

    def test_changed_literal_bytes(self):
        bound = json.loads(self.logs["bindings.json"])
        for key in ("chip", "original", "pdk", "bytes", "submission", "spice", "reference", "rtl"):
            with self.subTest(name=key):
                changed = bound | {key: "0" * 64}
                self.reject("bindings.json", evidence.encode(changed), "byte streams")

    def test_incomplete_replay(self):
        key = "wafer-replay.log"
        self.reject(key, self.logs[key][:-50], "incomplete kernel")

    def test_missing_theorem(self):
        key = "wafer-replay.log"
        for theorem in ("WAFERRelease.wafer", "IhpRelease.wafer", "IhpLibrary.masters",
                        "IhpRouting.registers", "LayoutInstance.hierarchical_lvs"):
            with self.subTest(theorem=theorem):
                changed = self.logs[key].replace(evidence.name_of(theorem).encode(), b"omitted")
                self.reject(key, changed, "missing declarations")

    def test_missing_mutation(self):
        key = "replay.log"
        changed = self.logs[key].replace(b"via rejected by forest", b"via accepted by forest")
        self.reject(key, changed, "missing fault check")
