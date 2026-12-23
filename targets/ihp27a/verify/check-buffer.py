#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the local buffer change and prepare a new LibreLane initial state."""
from pathlib import Path
import json, sys, re, hashlib
base,work=map(lambda x:Path(x).resolve(),sys.argv[1:3])
original,=base.glob('*-openroad-detailedrouting/state_out.json')
state=json.loads(original.read_text())
for view,suffix in [('nl','nl.v'),('pnl','pnl.v'),('def','def'),('odb','odb')]:
    old=Path(state[view])
    new=work/('tt_um_wasm1_wafer.'+suffix)
    assert old.exists() and new.stat().st_size>500000
    if view=='def':
        def sections(path):
            s=path.read_text()
            inst={line.split()[1]:line for line in s.split('\nCOMPONENTS ',1)[1].split('END COMPONENTS',1)[0].splitlines()[1:] if line.strip().startswith('- ')}
            nets={m[1]:m[0] for m in re.finditer(r"^\s*- (\S+).*? ;",s.split('\nNETS ',1)[1].split('END NETS',1)[0],re.M|re.S)}
            return inst,nets
        oi,on=sections(old)
        ni,nn=sections(new)
        assert len(oi)>14000 and len(on)>14000
        assert len(ni)==len(oi)+1 and len(nn)==len(on)+1
        assert all(ni[k]==v for k,v in oi.items())
        assert [k for k,v in on.items() if nn[k]!=v]==['_03231_']
        assert 'drt_slew_repair' in nn['_03231_']
        print('Original instances unchanged',len(oi),'unchanged original nets',len(on)-1)
    state[view]=str(new)
(work/'initial-state.json').write_text(json.dumps(state,indent=2)+'\n')
