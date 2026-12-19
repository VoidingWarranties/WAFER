#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Embed the unchanged little-endian ROM as an OCaml string."""
import pathlib
import sys

rom = pathlib.Path(sys.argv[1]).read_bytes()
if len(rom) != 22178 * 8 or any(rom[7::8]):
    raise ValueError("invalid tree ROM dimensions or word width")
print("let bytes =")
print('  "' + "".join("\\%03d" % x for x in rom) + '"')
print("""let rom =
  Parray.init (Uint63.of_int (String.length bytes / 8))
    (fun k -> Uint63.of_int (Int64.to_int (String.get_int64_le bytes (8 * k))))
    (Uint63.of_int 0)""")
