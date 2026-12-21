# SPDX-License-Identifier: Apache-2.0
"""Run the extracted controller and guarded RTL without Python memory services."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


def simulate(code, *calls, seed=0, limit=100_000_000, rc=0, catalog=None, events=None, trace=False,
             executable="build/rocq/wafer-run", timeout=60):
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / "program.wasm"
        if isinstance(code, str):
            subprocess.run(["wat2wasm", "-", "-o", src], input=code.encode(), check=True)
        else:
            src.write_bytes(code)
        cmd = ["prlimit", "--as=1073741824", "--stack=268435456", "--",
               executable, "--seed", str(seed), "--limit", str(limit)]
        if trace:
            cmd.append("--trace")
        if catalog is not None:
            count, blob = catalog
            path = src.with_suffix(".catalog")
            path.write_bytes(blob)
            cmd.extend(["--catalog", str(count), path])
        cmd.append(src)
        for name, *vs in calls:
            if name is None:
                cmd.extend(["--get-hex", vs[0].encode().hex()])
            else:
                cmd.extend(["--hex-name", name.encode().hex(), *map(str, vs)])
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if p.returncode != rc:
            raise AssertionError((p.returncode, p.stdout, p.stderr))
        rows = [json.loads(line) for line in p.stdout.splitlines()]
        if events is not None:
            events.extend(rows)
        rows = [row for row in rows if row["event"] != "phase"]
    if rc == 2:
        return p.stderr
    results = [(e.get("status"), None if e["bits"] is None else int(e["bits"], 16))
               for e in rows if e["event"] in ("return", "get")]
    if rc == 0:
        assert rows[0] == {"event": "publish"} and rows[-1]["event"] == "complete"
        assert len(results) == len(calls)
    return results, rows[-1]


class Station(unittest.TestCase):
    def test_globals(self):
        src = r"""(module (global $x (export "\00") (mut f64) (f64.const -0))
                   (func (export "set") (param f64) local.get 0 global.set $x))"""
        bits = 0xfff0000000000012
        result, _ = simulate(src, [None, "\0"], ["set", bits], [None, "\0"])
        self.assertEqual(result, [(None, 1 << 63), (0, None), (None, bits)])
        self.assertIn("unknown global", simulate(src, [None, "set"], rc=2))

    def test_exact_boot(self):
        result, clock = simulate("""(module (func (export "add") (result i32)
            i32.const 40 i32.const 2 i32.add))""", ["add"])
        self.assertEqual(result, [(0, 42)])
        self.assertEqual((clock["boot"], clock["guest"], clock["records"]), (470822, 286, 28933))
        code = """(module
            (global $g (mut i32) (i32.const 40))
            (func $inc global.get $g i32.const 1 i32.add global.set $g)
            (start $inc)
            (func (export "next") (result i32) call $inc global.get $g))"""
        for seed in (0, 0xfedcba98):
            result, clock = simulate(code, ["next"], ["next"], seed=seed)
            self.assertEqual(result, [(0, 42), (0, 43)])
            active = clock["boot"] + clock["guest"] + clock["start"] - clock["stalls"]
            self.assertEqual(active, 834133+341+2*537)
            self.assertEqual(clock["stalls"] == 0, seed == 0)

    def test_sparse_maximum(self):
        # Four gigabytes of memory and nearly 2^32 table entries under
        # a 1 GiB process limit. Include empty, overwritten and null slots.
        code = r"""(module
          (type $t (func (result i32)))
          (memory 65536)
          (data (i32.const -3) "ABX") (data (i32.const -2) "\00Z")
          (table 4294967295 funcref)
          (func $get (type $t) i32.const -1 i32.load8_u)
          (func $zero (type $t) i32.const 0)
          (elem (i32.const -2) $zero) (elem (i32.const -2) $get)
          (func (export "ind") (param i32) (result i32)
              local.get 0 call_indirect (type $t))
          (func (export "word") (result i32) i32.const -4 i32.load)
          (func (export "bad") i32.const -2 i64.const -1 i64.store)
          (func (export "grow") (result i32) i32.const 1 memory.grow)
          (func (export "set") i32.const -1 i32.const 244 i32.store8))"""
        last = 2**32 - 2
        result, _ = simulate(code, ["word"], ["ind", 0], ["ind", last], ["ind", last+1],
                             ["bad"], ["grow"], ["word"], ["set"], ["ind", last], seed=4321)
        self.assertEqual(result, [(0, 0x5a004100), (6, None), (0, 90), (6, None), (5, None),
                                  (0, 0xffffffff), (0, 0x5a004100), (0, None), (0, 244)])

    def test_growth_persists(self):
        result, _ = simulate("""(module
          (memory 0 2)
          (func (export "grow") (result i32) i32.const 1 memory.grow)
          (func (export "last") (result i32) i32.const 131071 i32.load8_u))""",
                             ["grow"], ["last"], ["grow"], ["last"], ["grow"])
        self.assertEqual(result, [(0, 0), (5, None), (0, 1), (0, 0), (0, 0xffffffff)])

    def test_typed_arguments(self):
        src = r"""(module (func (export "\00x") (param f64) (result f64) local.get 0)
                    (func (export "π") (param f32) (result f32) local.get 0)
                    (func (export "") (param i64) (result i64) local.get 0)
                    (func (export "sum") (param i32 i32) (result i32)
                      local.get 0 local.get 1 i32.add))"""
        vs = [0xfff0000000000012, 0xff800001, 0xffffffffffffffff, 42]
        result, _ = simulate(src, ["\0x", vs[0]], ["π", vs[1]], ["", vs[2]], ["sum", 40, 2])
        self.assertEqual(result, [(0, x) for x in vs])
        small = '(module (func (export "x") (param i32)))'
        for args in (["missing"], ["x", 1 << 32], ["x"]):
            with self.subTest(args=args):
                self.assertIn("unknown export or incorrect argument bits", simulate(small, args, rc=2))

    def test_outcomes(self):
        for src, event in [
            (b"", "malformed"),
            (b"\0asm\1\0\0\0"+bytes([5, 4, 1, 1, 2, 1]), "invalid"),
            ('(module (import "a" "b" (func)))', "unlinked"),
            ('(module (memory 0) (data (i32.const 0) "a"))', "segment"),
            ('(module (func unreachable) (start 0))', "start-trap"),
        ]:
            with self.subTest(reason=event):
                self.assertEqual(simulate(src, rc=3)[1]["event"], event)
        self.assertEqual(simulate("(module)", limit=7+62296, rc=4)[1]["event"], "timeout")
        self.assertEqual(simulate("(module)", limit=7+62299)[1]["boot"], 62297)
        _, result = simulate('(module (func (export "spin") loop br 0 end))',
                             ["spin"], limit=700000, rc=4)
        self.assertEqual(result["event"], "timeout")
        self.assertGreater(result["guest"], 0)


if __name__ == "__main__":
    unittest.main()
