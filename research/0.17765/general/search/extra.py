from search import *
source=Path('wgrid')
def save(idx):
 base=np.load(source/f'{idx}.npz')
 x=a[idx]
 n=0
 for t in [1,2,3,4,5]:
    D=base['d'].copy()
    for j,y in enumerate(b):
        p=base['p'][j]
        m,b0,b1=p
        th=np.r_[b0,np.full(3,b1),np.zeros(7)][:,None]/m
        beta=[1/y,.58/y,1.19/y,1.54/y,2.45/y,4.73][t]
        if .69<=x<=1.41 and .54<=y<=3.81:
          for k,u in enumerate(z):
            if .84<=u<=2.901:
                v,w,_=upper(x,[y],u,r,1-m,th,aa=True,z2=beta)
                D[j,k]=w
                n+=1
    np.savez(Path(sys.argv[2])/f'{idx}_{t}.npz',d=D)
 print(idx,n,flush=True)
def export2():
    with open(Path(sys.argv[2])/'extra.txt','w') as f:
        for t in [1,2,3,4,5]:
            mass=np.stack([np.load(Path(sys.argv[2])/f'{i}_{t}.npz')['d'] for i in range(len(a))])
            g=np.maximum(0,mass.reshape(-1,44))
            g=np.rint(1e8*g/g.sum(1)[:,None]).astype(int)
            g[np.arange(len(g)),g.argmax(1)]+=10**8-g.sum(1)
            np.savetxt(f,g,fmt='%d')
if __name__=='__main__':
 folder=Path(sys.argv[2]);folder.mkdir(exist_ok=True)
 with cf.ProcessPoolExecutor(5) as ex:
    list(ex.map(save,sorted([i for i in range(len(a)) if not (folder/f'{i}_5.npz').exists()],key=lambda i:abs(a[i]-.99))))
 export2()
