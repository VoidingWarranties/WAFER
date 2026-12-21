#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Embed an exact stream with its byte extent. No geometric parsing here."""
from hashlib import sha256
from pathlib import Path
import sys

from evidence import header, include, payload

LIBRARY = "c0cce10fedffd4f5b3eb4c95bbefd2b035c33bfb9264d35c8495743b3b852911"


def embed(path, root, name):
    data = path.read_bytes()
    digest = sha256(data).hexdigest()
    if name == "pdk" and digest != LIBRARY:
        raise SystemExit("Unreviewed SKY130 HD GDS library")
    if not data or len(data) >= 2**30:
        raise SystemExit("Invalid GDS byte extent")
    root.mkdir(parents=True, exist_ok=True)
    (root / (name + ".sha256")).write_text(f"{digest}  {path}\n")
    header(sys.stdout, arrays=False)
    print("From WAFER Require Import BlockFile.")
    names = []
    block_size = 16384 * 7
    for offset in range(0, len(data), block_size):
        label = f"{name}_block{len(names)}"
        names.append(label)
        chunk = data[offset:offset+block_size]
        payload(root, label, (int.from_bytes(chunk[i:i+7], "little")
                              for i in range(0, len(chunk), 7)))
    include(sys.stdout, root, names)
    print("Definition stream := BlockFile.pack [" +
          ";".join(names) + f"] {len(data)}%uint63.")


if __name__ == "__main__":
    embed(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
