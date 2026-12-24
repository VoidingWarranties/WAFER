#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Keep the original long Metal4 trunk. Connect only the local buffer pins."""
import sys, re, hashlib
from pathlib import Path
base,w=map(lambda s:Path(s).resolve(), sys.argv[1:3])
old,=base.glob('*-openroad-detailedrouting/tt_um_wasm1_wafer.def')
new=w/'tt_um_wasm1_wafer.def'
def netdefs(path):
    return {m[1]:m[0].strip() for m in re.finditer(r"^\s*- (\S+).*? ;",path.read_text().split('\nNETS ',1)[1].split('END NETS',1)[0],re.M|re.S)}
on,nn=netdefs(old),netdefs(new)
assert len(nn)==len(on)+1
added,=nn.keys()-on.keys()
assert added.startswith('drt_slew_branch')
orig=on['_03231_']
assert '(_11667_' not in orig and '( _11667_ Y )' in orig
local=nn['_03231_']
assert 'drt_slew_repair' in local and local.endswith('+ USE SIGNAL ;')
assert 'drt_slew_repair' in nn[added] and nn[added].endswith('+ USE SIGNAL ;')
route=orig[orig.index('+ ROUTED '):].replace('  ;','').rstrip(' ;')
assert route.count('( 751680 231420 )')==5
assert route.count('Metal4 ( 751680 127680 ) ( * 231420 )')==1
keep=[l for l in route.splitlines() if '( 751680 231420 )' not in l]
keep='\n'.join(keep).replace('Metal4 ( 751680 127680 ) ( * 231420 )','Metal4 ( 751680 127680 ) ( * 229320 )')
assert len(keep)>1500
# Dimensions are nm. X is on the old net, A is on the short new net.
route=f"""VERSION 5.8 ;
DIVIDERCHAR "/" ;
BUSBITCHARS "[]" ;
DESIGN tt_um_wasm1_wafer ;
UNITS DISTANCE MICRONS 1000 ;
NETS 2 ;
    {local[:-1].strip()}
      {keep}
      NEW Metal3 ( 747840 229320 ) ( 751680 * )
      NEW Metal2 ( 747840 229320 ) ( * 231420 )
      NEW Metal3 ( 751680 229320 ) Via3_XY
      NEW Metal2 ( 747840 229320 ) Via2_YX
      NEW Metal1 ( 747840 231420 ) Via1_YY ;
    {nn[added][:-1].strip()}
      + ROUTED Metal3 ( 748800 231420 ) ( 751680 * )
      NEW Metal2 ( 748800 231420 ) ( * 232260 )
      NEW Metal1 ( 751680 231420 ) Via1_YY
      NEW Metal2 ( 751680 231420 ) Via2_YX
      NEW Metal2 ( 748800 231420 ) Via2_YX
      NEW Metal1 ( 748800 232260 ) Via1_XY
      NEW Metal2 ( 751680 231420 ) RECT ( -100 -570 100 0 ) ;
END NETS
END DESIGN
"""
(w/'links.def').write_text(route)
print('Wrote two connections using the existing Metal4 trunk')
