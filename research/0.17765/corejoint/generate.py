"""Optional LP search. Requires SciPy and NumPy. Verification is independent."""
from verify import *
from local import opt
from functools import lru_cache
import numpy as np
@lru_cache(None)
def find(label,g):
    spec=cases[label]
    b,z,cap,hi,lo,_,_=spec
    val,x,y=opt(b=float(b),z=float(z),c=float(c),mode=1,Z=(4.8,4.8),add=True,
        crossu=False,g=float(g),pe=[(0,float(hi if t<3 else lo)) for t in blocks],hh=[float(x) for x in H],cap=float(cap),r=float(r))
    assert val>float(eps),(g,val)
    arr=np.rint(np.stack([x,y]).reshape(18,len(H)).T*scale).astype(np.int64).tolist()
    row=[str(g),*arr]
    return row,knot(spec,row)
def split(label,l,h):
    a,b=find(label,l),find(label,h)
    f,s=controls(a[1],b[1])
    if f>eps and s>=0:return [a[0]]
    assert h-l>F(1,10**7),(l,h,f,s)
    m=(l+h)/2
    return split(label,l,m)+split(label,m,h)
if __name__=='__main__':
    out={}
    for label,spec in cases.items():
        l,h=spec[-2:]
        data=split(label,l,h)+[find(label,h)[0]]
        out[label]=data
        print(label,len(data)-1)
    Path(__file__).with_name('profiles.json').write_text(json.dumps(out,separators=(',',':')))
