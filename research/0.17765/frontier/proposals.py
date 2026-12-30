"""Optional search for density hints at both faces of the central slab."""
from fast import upper
import numpy as np, concurrent.futures as cf
with open("mesh.txt") as fp:
    assert fp.readline().split()==['21','25','26']
    a,b,z=[np.fromstring(fp.readline(),sep=' ')/1e7 for _ in range(3)]
    p=np.array([np.fromstring(fp.readline(),sep=' ') for _ in range(525)]).reshape(21,25,3)/1e7
def generate(ij):
    i,j=ij
    x,y=a[i],b[j]
    m,b0,b1=p[i,j]
    th=np.r_[b0,np.full(3,b1),np.zeros(7)][:,None]/m
    M=[]
    for beta in [1/y,.58/y,1.19/y,1.54/y,2.45/y,4.89]:
        for u in z:
            v,w,_=upper(x,[y],u,.16999,1-m,th,aa=True,z2=max(.204,min(4.89,beta)))
            M.append(w)
    return np.array(M).reshape(6,26,44)
if __name__=='__main__':
    with cf.ProcessPoolExecutor(4) as ex:
        mass=np.stack(list(ex.map(generate,[(i,j) for i in [8,9] for j in range(25)]))).transpose(1,0,2,3)
        g=np.maximum(0,mass.reshape(-1,44))
        g=np.rint(1e8*g/g.sum(1)[:,None]).astype(int)
        g[np.arange(len(g)),g.argmax(1)]+=10**8-g.sum(1)
        np.savetxt('extra.txt',g,fmt='%d')