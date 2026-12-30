from verify import *
import warnings
warnings.filterwarnings('ignore')
def solve(args):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    n,A=generate(*args)
    # normalized Farkas ray
    V=np.zeros((len(A),n+1))
    b=[]
    for i,(p,c,s) in enumerate(A):
        for j,e in p.items(): V[i,j]=float(e)
        V[i,n]=int(s=='H')
        b.append(float(c))
    z=linprog([0]*n+[-1],csr_matrix(V),b,bounds=[(0,1)]*n+[(-10,10)],method='highs',options={'threads':1})
    if not z.success:raise ValueError(z.message)
    scale=10**10
    lam={i:int(round(-u*scale)) for i,u in enumerate(z.ineqlin.marginals) if -u>.5/scale}
    return -z.fun,lam

def main():
    import time
    start=time.time()
    nn=0
    def go(b0,b1,w0,w1,d=0):
        nonlocal nn
        args=params(b0,b1,w0,w1)
        v,lam=solve(args)
        if v<-.0000013 and check(args,lam)<-F('1e-6'):
            nn+=1
            return lam
        if d>=19 or (d==0 and solve(params(b0,b0,w0,w0))[0] > -1.e-6):raise RuntimeError(args,v)
        if 2*(b1-b0)>(w1-w0)*(b0+F('.4')):
            mid=(b0+b1)/2
            return ['b',go(b0,mid,w0,w1,d+1),go(mid,b1,w0,w1,d+1)]
        mid=(w0+w1)/2
        return ['w',go(b0,b1,w0,mid,d+1),go(b0,b1,mid,w1,d+1)]
    out=[]
    for i,(l,h,w) in enumerate(bands):
        out.append(go(l,h,w,F('4.89')))
        print(i,'total',nn,'sec',round(time.time()-start,1),flush=True)
    Path('core.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf8')
if __name__=='__main__':main()
