from pathlib import Path
import numpy as np,sys
d=Path(sys.argv[1]);axes=np.load(d/'axes.npz')
a,b,z=[axes[n] for n in 'abz']
slab=[np.load(d/f'{i}.npz') for i in range(len(a))]
pol=np.stack([s['p'] for s in slab]);mass=np.stack([s['d'] for s in slab])
def save(name,a,b,z,pol,mass):
 with open(name,'w') as f:
    print(len(a),len(b),len(z),file=f)
    for v in (a,b,z):print(*np.rint(v*1e7).astype(int),file=f)
    np.savetxt(f,np.rint(pol.reshape(-1,3)*1e7).astype(int),fmt='%d')
    g=np.maximum(0,mass.reshape(-1,44))
    g=np.rint(1e8*g/g.sum(1)[:,None]).astype(int)
    g[np.arange(len(g)),g.argmax(1)]+=10**8-g.sum(1)
    np.savetxt(f,g,fmt='%d')
if __name__=='__main__':save(d/'mesh.txt',a,b,z,pol,mass)
