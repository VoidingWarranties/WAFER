#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Embed the complete pinned device deck. All parsing happens in Rocq."""
import hashlib
from pathlib import Path
import sys

from evidence import blocks, header, payload

SHA = "304da9725492089107bb20840a4020558b028487d300f8df79bbbad5332aaa99"


def main(path, root):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA:
        raise SystemExit("Unreviewed SKY130 HD device deck")
    root.mkdir(parents=True, exist_ok=True)
    payload(root, "spice", (int.from_bytes(data[i:i + 7], "little")
                            for i in range(0, len(data), 7)))
    header(sys.stdout, arrays=False)
    blocks(sys.stdout, root, ["spice"])
    print(f"Definition extent := {len(data)}%uint63.")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
