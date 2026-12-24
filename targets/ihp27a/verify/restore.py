#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Extract a pinned pre-buffer checkpoint into a new LibreLane run directory."""
from pathlib import Path
import hashlib, json, tarfile, sys
src,base=map(lambda x:Path(x).resolve(),sys.argv[1:3])
assert hashlib.sha256(src.read_bytes()).hexdigest()=='2a44098f4ad2e87d320ba6124f7633b5ba8322bc8b31996d51087513186eaf76'
dest=base/'44-openroad-detailedrouting'
dest.mkdir(exist_ok=False,parents=True)
with tarfile.open(src, mode='r:xz') as tar:
    for item in tar:
        assert item.isfile() and Path(item.name).parent==Path('checkpoint')
        file=dest/Path(item.name).name
        file.write_bytes(tar.extractfile(item).read())
sha=json.loads((dest/'hashes.json').read_text())
state=json.loads((dest/'portable.json').read_text())
for key,rel in list(state.items()):
    if key=='metrics':
        continue
    path=dest/rel
    assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest()==sha[rel]
    state[key]=str(path)
(dest/'state_out.json').write_text(json.dumps(state,indent=2)+'\n')
print('Verified pre-buffer checkpoint at',dest)
