#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pack proposed spanning-tree hints into primitive-array literals."""
import sys
from pathlib import Path

from evidence import blocks, header

root = Path(sys.argv[1])
size = (root / "hints.bin").stat().st_size
if not (0 < size <= 4194303 * 8 and size % 8 == 0):
    raise ValueError("forest size")
header(sys.stdout, arrays=False)
blocks(sys.stdout, root, ["hints"])
