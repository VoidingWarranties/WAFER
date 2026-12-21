# SPDX-License-Identifier: Apache-2.0
"""Drive the extracted host service with only raw catalog and guest bytes."""
from pathlib import Path
import unittest

from boot import catalogue
from wafer import F32, F64, I32, I64, MASK, Function, Global, Memory, Table
from station import simulate


def catalog(env):
    blob, objects = catalogue(env)
    return len(objects), blob


def hosted():
    # Select the second object in each space. The first is unused.
    return catalog({
        "unused": {"t": Table(4, 4), "m": Memory(2, 2),
                   "f": Function(([], [I32])), "g": Global(I32, 0, 256)},
        "env": {"begin": Function(([], [])),
                "echo": Function(([I32, F64, I64, F32], [F64])),
                "offset": Global(I32, 0, MASK - 1), "memory": Memory(65536, None),
                "table": Table(MASK, None)},
    })


def alias_catalog():
    return catalog({"env": {"g": Global(I32, 1, 40), "h": Global(I32, 1, 40)}})


def history(events):
    return [[(t, int(x, 16)) for t, x in e["args"]] for e in events if e["event"] == "callback"]


class Hosted(unittest.TestCase):
    def test_aliases(self):
        src = Path("examples/aliases.wat").read_text()
        events = []
        results, counts = simulate(src, [None, "left"], [None, "right"], ["next"], ["stop", 255],
                                   ["read"], [None, "left"], [None, "right"], [None, "other"],
                                   catalog=alias_catalog(), events=events)
        self.assertEqual(results, [(None, 41), (None, 41), (0, 42), (1, None),
                                   (0, 255), (None, 255), (None, 255), (None, 40)])
        self.assertEqual((counts["boot"], counts["start"], counts["guest"]),
                         (1825451, 341, 436 + 211 + 186))
        self.assertEqual(history(events), [])

    def test_imported_start_direct_indirect_and_persistence(self):
        src = Path("examples/hosted.wat").read_text()
        sig_nan = 0xfff0000000000012
        calls = [[None, "offset"], ["last"], ["begin"], ["direct", 42, sig_nan, 4, 0x7faabbcc],
                 ["indirect", 1 << 63, MASK - 1], ["indirect", 7, 0], ["indirect", 7, MASK],
                 ["trap"], ["last"], ["indirect", sig_nan, MASK - 1]]
        clocks = []
        for seed in (0, 0xabcde):
            events = []
            results, counts = simulate(src, *calls, seed=seed, catalog=hosted(), events=events, trace=True)
            self.assertEqual(results, [(None, MASK - 1), (0, 90), (0, None), (0, sig_nan),
                                       (0, 1 << 63), (6, None), (6, None), (1, None),
                                       (0, 33), (0, sig_nan)])
            self.assertEqual(history(events), [[], [],
                [("i32", 42), ("f64", sig_nan), ("i64", 4), ("f32", 0x7faabbcc)],
                [("i32", 90), ("f64", 1 << 63), ("i64", 2**64-1), ("f32", 1 << 31)],
                [], [("i32", 33), ("f64", sig_nan), ("i64", 2**64-1), ("f32", 1 << 31)]])
            if not seed:
                self.assertEqual(counts["start"], 117)
            phases = [e for e in events if e["event"] == "phase"]
            self.assertEqual([p["phase"] for p in phases], ["boot", "start"] + ["call"] * 9)
            self.assertEqual([p["active"] for p in phases],
                             [2912033, 117, 280, 117, 130, 722, 551, 537, 411, 280, 722])
            self.assertEqual([p["callbacks"] for p in phases], [0, 1, 1, 2, 3, 4, 4, 4, 5, 5, 6])
            clocks.append(counts["start"] + counts["guest"] + counts["boot"] - counts["stalls"])
            self.assertEqual(sum(p["active"] for p in phases), clocks[-1])
        self.assertEqual(*clocks)

    def test_scalar_and_empty(self):
        events = []
        src = """(module
            (import "m" "z" (func $z (param i32) (result f64)))
            (import "m" "f" (func $f (param i64 i64) (result i64)))
            (export "z" (func $z)) (export "f" (func $f)))"""
        cat = catalog({"m": {"f": Function(([I64, I64], [I64])), "z": Function(([I32], [F64]))}})
        results, counts = simulate(src, ["z", 2], ["f", 2**64 - 1, 42], events=events, catalog=cat)
        self.assertEqual(results, [(0, 0), (0, 2**64 - 1)])
        self.assertEqual(counts["guest"], 260)
        self.assertEqual(history(events), [[("i32", 2)], [("i64", 2**64 - 1), ("i64", 42)]])
        self.assertIn("argument bits", simulate(src, ["z", 1 << 32], catalog=cat, rc=2))

    def test_trapping_start(self):
        events = []
        src = """(module
            (import "m" "f" (func $f (param i32)))
            (func $s i32.const 12 call $f unreachable) (start $s)
            (func (export "hidden") i32.const 13 call $f))"""
        cat = catalog({"m": {"f": Function(([I32], []))}})
        _, result = simulate(src, ["hidden"], rc=3, catalog=cat, events=events)
        self.assertEqual(result["event"], "start-trap")
        self.assertEqual(history(events), [[("i32", 12)]])
        self.assertNotIn("publish", [row["event"] for row in events])

    def test_import_checks(self):
        src = '(module (import "a" "v" (global i32)) (export "v" (global 0)))'
        for obj in [Global(I32, 1, 3), Global(I64, 0, 3), Memory(0, 0)]:
            cat = catalog({"a": {"v": obj}})
            self.assertEqual(simulate(src, rc=3, catalog=cat)[1]["event"], "unlinked")
        cat = catalog({"a": {"v": Global(I32, 0, 3)}})
        self.assertEqual(simulate(src, [None, "v"], catalog=cat)[0], [(None, 3)])
        self.assertEqual(simulate(src, rc=3, catalog=(1, cat[1][:-1]))[1]["event"], "disagreement")
        self.assertEqual(simulate(src, rc=3, catalog=(0, b""))[1]["event"], "unlinked")

    def test_imported_memory_growth(self):
        src = r"""(module
            (import "m" "mem" (memory 1 2))
            (data (i32.const 65535) "A")
            (func (export "grow") (result i32) i32.const 1 memory.grow)
            (func (export "cross") (result i32) i32.const 65535 i32.load))"""
        cat = catalog({"m": {"mem": Memory(1, 2)}})
        results, _ = simulate(src, ["cross"], ["grow"], ["cross"], ["grow"], catalog=cat)
        self.assertEqual(results, [(5, None), (0, 1), (0, 65), (0, MASK)])
        bad = src.replace('65535) "A"', '65535) "AB"')
        self.assertEqual(simulate(bad, catalog=cat, rc=3)[1]["event"], "segment")


if __name__ == "__main__":
    unittest.main()
