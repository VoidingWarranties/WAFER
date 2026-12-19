#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Frame the exact three-byte board samples as little-endian Rocq words."""
import hashlib
from pathlib import Path
import sys


def frame(source, target):
    raw = source.read_bytes()
    if len(raw) != 3 * 31233:
        raise ValueError("expected 31233 three-byte samples")
    digest = hashlib.sha256(raw).hexdigest()
    if digest != "5ddd2d1c93e0089b184186d2c171d1854b25952af20604dcbc58a962bcfd1322":
        raise ValueError("review the changed board trace before certifying it")
    packed = b"".join(raw[i:i+3]+bytes(5) for i in range(0, len(raw), 3))
    target.write_bytes(packed)
    words = target.read_bytes()
    if any(words[k::8] != raw[k::3] for k in range(3)) or any(any(words[k::8]) for k in range(3, 8)):
        raise ValueError("board trace conversion failed")
    print(f"{digest}  {source}")


if __name__ == "__main__":
    frame(*map(Path, sys.argv[1:]))
