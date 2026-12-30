"""Optional floating-point search only. Run focus.py to verify."""
from local import opt
from verify import H,c,r,scale
import numpy as np, json
from pathlib import Path
pe=[(.130,.133)]*2+[(.074,.133)]+[(.074,.077)]*2+[(0,.077)]+[(0,0)]*4
v,x,y=opt(b=1.8,z=1.5,c=.28,mode=1,Z=(5/9,4.8),add=True,
          g=[.2218,.2238],pe=pe,hh=list(map(float,H)),cap=.819,r=float(r),reserve=.0008)
print('search slack',v)
out=np.rint(np.stack([x,y]).reshape(18,len(H)).T*scale).astype(np.int64).tolist()
Path(__file__).with_name('focus.json').write_text(json.dumps(out))
