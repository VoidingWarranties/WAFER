# SPDX-License-Identifier: Apache-2.0
"""Independent input to the extracted evaluator and the real guarded pins."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from integration import assemble
from sable import Function, Global, I32
from station import simulate
from station_host import catalog, history
from treeboot import profile

PROGRAM = "build/rocq/sable-tree"
HEADER = b"\0asm\1\0\0\0"
ADD = Path("formal/pilot/add.wat").read_text()
ALIAS = """(module
  (import "" "" (global $g (mut i32))) (import "" "" (global $h (mut i32)))
  (func $f i32.const 42 global.set $g) (start $f) (export "" (global $h)))"""
CALL = """(module
  (import "" "" (func $e (param i32) (result i32)))
  (func (export "x") (param i32) (result i32) local.get 0 call $e))"""
TRAP = """(module (func $f unreachable) (start $f))"""


def measure(code, cat=(0, b""), fuel=1 << 38, rc=0, extra=(), timeout=240):
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / "input.wasm"
        src.write_bytes(code)
        count, blob = cat
        data = src.with_suffix(".catalog")
        data.write_bytes(blob)
        cmd = ["prlimit", "--as=1073741824", "--stack=268435456", "--", PROGRAM,
               "--measure", str(fuel), "--catalog", str(count), data, *extra, src]
        run = subprocess.run(cmd, capture_output=True, timeout=timeout, text=True)
        if run.returncode != rc:
            raise AssertionError((cmd, run.returncode, run.stdout[:320], run.stderr))
        return json.loads(run.stdout) if rc != 2 else run.stderr


def pins(code, *calls, **kwargs):
    events = []
    results, end = simulate(code, *calls, executable=PROGRAM,
                            limit=kwargs.pop("limit", 4_000_000_000),
                            timeout=24_000, events=events, trace=True, **kwargs)
    return results, end, events


def aliases():
    return catalog({"": {"": Global(I32, 1, 41)}})


def callbacks():
    return catalog({"": {"": Function(([I32], [I32]))}})


class Measure(unittest.TestCase):
    def test_budget(self):
        self.assertEqual(measure(b"", fuel=12515, rc=4), {"event": "limit"})
        self.assertEqual(measure(b"", fuel=12516),
                         dict(event="measure", moves=12516, active=704*12516+242, words=[1]))
        self.assertIn("operation budget", measure(b"", fuel=-1, rc=2))
        self.assertIn("pin options", measure(b"", extra=["--trace"], rc=2))

    def test_distinctions(self):
        for code, cat, status in [
            (HEADER, (1, b""), 6),
            (HEADER + b"\x00\x81\0\0", (0, b""), 0),
            (HEADER + b"\x01\x05\0", (0, b""), 1),
            (assemble("(module (func (result i32)))", "--no-check"), (0, b""), 2),
            (assemble(CALL), (0, b""), 3),
            (assemble('(module (memory 0) (data (i32.const 0) "!"))'), (0, b""), 4),
            (assemble(ADD), (0, b""), 0),
            (assemble(ALIAS), aliases(), 0),
            (assemble(CALL), callbacks(), 0),
            (assemble(TRAP), (0, b""), 0),
        ]:
            with self.subTest(size=len(code), status=status):
                words, stats = profile(code, *cat)
                self.assertEqual(words[0], status)
                observed = measure(code, cat)
                self.assertEqual(observed, dict(event="measure", moves=stats.moves,
                                                 active=704*stats.moves+242, words=words))


class Pins(unittest.TestCase):
    def test_empty(self):
        result, end, events = pins(b"", seed=774, rc=3)
        self.assertFalse(result)
        self.assertEqual((end["event"], end["status"], end["reason"]), ("malformed", 10, 1))
        self.assertEqual([e["event"] for e in events], ["phase", "malformed"])
        self.assertEqual(events[0]["active"], 704*12516+242)
        self.assertGreater(end["stalls"], 0)

    def test_stop(self):
        result, end, events = pins(HEADER, limit=2000, rc=4)
        self.assertFalse(result)
        self.assertEqual(end["event"], "timeout")
        self.assertEqual(events, [end])


class Session(unittest.TestCase):
    def check(self, source, *calls, cat=(0, b""), rc=0):
        code = assemble(source)
        predicted = measure(code, cat)
        result, end, events = pins(code, *calls, seed=0xB007, rc=rc, catalog=cat)
        self.assertEqual(events[0], dict(event="phase", phase="boot",
                                         active=predicted["active"], callbacks=0))
        self.assertGreater(end["stalls"], 0)
        if rc == 0:
            active = end["boot"] + end["start"] + end["guest"] - end["stalls"]
            self.assertEqual(sum(e["active"] for e in events if e["event"] == "phase"), active)
        print(end, flush=True)
        return result, end, events

    def test_publication(self):
        result, end, events = self.check(ADD, ["add"], ["add"])
        self.assertEqual(result, [(0, 42), (0, 42)])
        self.assertEqual(end["start"], 0)
        self.assertEqual([e["active"] for e in events if e["event"] == "phase"],
                         [704*2030540+242, 286, 286])

    def test_callback(self):
        result, _, events = self.check(CALL, ["x", 42], ["x", 0xffffffff], cat=callbacks())
        self.assertEqual(result, [(0, 42), (0, 0xffffffff)])
        self.assertEqual(history(events), [[("i32", 42)], [("i32", 0xffffffff)]])

    def test_shared_start(self):
        result, end, events = self.check(ALIAS, [None, ""], cat=aliases())
        self.assertEqual(result, [(None, 42)])
        self.assertGreater(end["start"], 0)
        self.assertEqual([e["event"] for e in events], ["phase", "phase", "publish", "get", "complete"])

    def test_trapping_start(self):
        result, end, events = self.check(TRAP, rc=3)
        self.assertEqual(result, [])
        self.assertEqual((end["event"], end["status"]), ("start-trap", 1))
        self.assertNotIn("publish", [e["event"] for e in events])


if __name__ == "__main__":
    unittest.main()
