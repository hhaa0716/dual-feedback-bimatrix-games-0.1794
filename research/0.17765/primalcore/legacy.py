from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import json
r=F('0.16999')
R=1-r
def row():
    return defaultdict(F)
def plus(x,y,z=1):
    for j,w in y.items():x[j]+=w*z
def generate(al,ah,wl,wh,n):
    al,ah,wl,wh=map(F,[al,ah,wl,wh])
    w=r*wl+R*wh
    tau=F('1e-7')
    A=[]
    def lt(q,c,s):
        A.append((dict(q),c,s))
    # 4 fields per control = delta, Y, Z=(al/a) X_e, G
    s=12*n
    nv=s+1
    dbar=row()
    ybar=row()
    gbar=row()
    for j in range(0,s,4):
        lt({j:-w,j+1:1,j+3:-1},-r*(1+wl)+tau,'w')
        lt({j+2:1,s:-1},0,'Z')
        dbar[j]+=F(1,3*n)
        ybar[j+1]+=F(1,3*n)
        gbar[j+3]+=F(1,3*n)
    lt({s:-1},-al/ah,'a')
    q=row();plus(q,dbar,-1)
    lt(q,-r+tau,'tau')
    q=row();plus(q,gbar);plus(q,ybar,-1);plus(q,dbar,-1)
    lt(q,tau,'M')
    for i in range(n):
        for right in [0,1]:
            q=row();p=row()
            plus(q,dbar);plus(q,ybar,-ah)
            plus(p,ybar,-al);p[s]+=r
            for j in range(i,n):
                for o in range(3):
                    u=F(0) if i<j else F(o if right else 2-o,3)
                    v=F(1,3*n) if i<j else (i*u+F(([0,0,3] if right else [0,2,1])[o],3))/n
                    idx=12*j+4*o
                    q[idx]+=u-v
                    q[idx+1]+=ah*v
                    p[idx+2]+=v-u
                    p[idx+3]+=al*v
            assert all(c>=0 for j,c in q.items() if j%4==0)
            lt(q,tau,'H')
            lt(p,tau,'H')
    return nv,A

def check(args,lam):
    n,A=generate(*args)
    V=row();c=F(0)
    assert lam and all(0<=j<len(A) for j in lam)
    for i,h in lam.items():
        assert h>0 and type(h)==int
        e,f,s=A[i]
        plus(V,e,h)
        c+=h*f
    return (c+sum(max(0,-x) for x in V.values()))/10**10

GOALS=[
('.25','.2'),('.3','.55'),('.4','1'),('.5','1.4'),('.6','1.7'),
('.7','1.95'),('.8','2.15'),('.9','2.35'),('1','2.5'),('1.1','2.65'),
('1.2','2.8'),('1.25','2.85'),('1.4','3'),('1.6','3.15'),('1.8','3.3'),
('2','3.45'),('2.5','3.7'),('3','3.8'),('3.5','3.95'),('4','4.25'),('4.5','4.55'),('4.8','4.75')]
def main():
    if not __debug__: raise RuntimeError('Use standard assertion checking.')
    alpha=F('.2')
    assert alpha<r/R and R/r<F('4.9')
    assert 3060*3*10**12%12==0
    data=json.loads(Path(__file__).with_name('legacy.json').read_text(encoding='utf8'))
    assert len(data)==len(GOALS)
    total=0;worst=None
    for (ah,wl),cert in zip(GOALS,data):
        assert r/R<F(ah)<R/r
        assert R-r*F(ah)>F('.01')
        edge=F(wl)
        records=[]
        for wh,d in cert:
            assert edge<F(wh)<=F('4.9')
            lam={int(i):v for i,v in d.items()}
            ub=check((alpha,F(ah),edge,F(wh),12),lam)
            assert ub < -F('1e-6'),(ah,edge,wh,ub)
            records.append(ub)
            edge=F(wh)
        assert edge==F('4.9')
        total+=len(records)
        print('a <=',ah,', w >=',wl, 'intervals',len(records),'upper',float(max(records)))
        worst=max(records) if worst is None else max(worst,max(records))
    print('PASS',total,'boxes. Largest exact bound:',worst,'~',float(worst))
if __name__=='__main__':main()
