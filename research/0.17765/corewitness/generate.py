"""Optional generation of a cross-history witness. Requires SciPy and NumPy."""
from pathlib import Path
from opt5 import opt
import numpy as np
import json
h=[200,180,100,80,60,60,60,60,200]
out=[]
for a in [[.98,1.],[1.,1.02]]:
 block=[]
 for g in range(210,251,5):
    v,X,Y=opt(a=a,z=[4.8,4.88],b=[1.78,1.82],g=g/1000,hh=h,Z=(4.88,1.6,1.8),mode=2,cap=.79,BL=2.,bb=4.88,minus=.00008)
    print(a,g,v,flush=True)
    assert v>0
    block.append([g,np.rint(X*10**9).astype(np.int64).tolist(),np.rint(Y*10**9).astype(np.int64).tolist()])
 out.append(block)
Path(__file__).with_name("witness.json").write_text(json.dumps(out,separators=(',',':')),encoding='utf8')
