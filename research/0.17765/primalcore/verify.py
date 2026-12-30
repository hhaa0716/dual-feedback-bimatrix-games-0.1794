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
def generate(al,ah,bl,bh,wl,wh,n):
    bl,bh=map(F,[bl,bh]); b=r*bl+R*bh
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
        lt({j+1:b,j:-1},R*bh-r+tau,'b')
        lt({j+2:1,j+3:b},R*(1+bh)+tau,'b')
        lt({j+2:1,j+3:1},2-r/R,0)
        dbar[j]+=F(1,3*n)
        ybar[j+1]+=F(1,3*n)
        gbar[j+3]+=F(1,3*n)
    lt({s:-1},-al/ah,'a')
    q=row();plus(q,dbar,-1)
    lt(q,-r+tau,'tau')
    q=row();plus(q,gbar);plus(q,ybar,-1);plus(q,dbar,-1)
    lt(q,tau,'M')
    q=row();plus(q,ybar);plus(q,dbar);lt(q,1+tau,'M')
    for i in range(n):
        for right in [0,1]:
            q=row();p=row()
            score=row();plus(score,dbar,-1);plus(score,ybar,-1)
            plus(q,dbar);plus(q,ybar,-ah)
            plus(p,ybar,-al);plus(p,dbar,al/ah)
            for j in range(i,n):
                for o in range(3):
                    u=F(0) if i<j else F(o if right else 2-o,3)
                    v=F(1,3*n) if i<j else (i*u+F(([0,0,3] if right else [0,2,1])[o],3))/n
                    idx=12*j+4*o
                    q[idx]+=u-v
                    q[idx+1]+=ah*v
                    p[idx+2]+=v-u
                    p[idx+3]+=al*v
                    score[idx+3]+=v
            assert all(c>=0 for j,c in q.items() if j%4==0)
            lt(q,tau,'H')
            lt(p,tau,'H')
            lt(score,tau,'M')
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


lower=F('.98')
upper=F('1.02')
n=12
# disjoint rectangles. Each band supplies a lower boundary w.
bands=[tuple(map(F,line.split())) for line in '''
.204 .29 .204
.29 .31 .99
.31 .33 1.35
.33 .35 1.7
.35 .37 2.10
.37 .39 2.35
.39 .60 2.48
.60 .90 2.43
.90 1.2 2.39
1.2 1.5 2.33
1.5 1.8 2.25
1.8 2.1 2.17
2.1 2.5 2.08
2.5 3 2.00
3 3.5 1.95
3.5 4 1.92
4 4.89 1.89
'''.strip().splitlines()]
def params(b0,b1,w0,w1):
    return (lower,upper,b0,b1,w0,w1,n)
def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    capture=json.loads(Path(__file__).with_name('core.json').read_text(encoding='utf8'))
    assert len(capture)==len(bands)
    q=r/R
    L=R/r
    assert F('.204')<=q<lower<upper<L<=F('4.89')
    assert 3060*3*10**12%n==0
    edge=F('.204')
    volume=F(0)
    score=F(-10)
    boxes=0
    def visit(c,b0,b1,w0,w1):
        nonlocal boxes,score
        if isinstance(c,list):
            t,x,y=c
            assert t in ('b','w')
            if t=='b':
                mid=(b0+b1)/2
                visit(x,b0,mid,w0,w1);visit(y,mid,b1,w0,w1)
            else:
                mid=(w0+w1)/2
                visit(x,b0,b1,w0,mid);visit(y,b0,b1,mid,w1)
            return
        assert isinstance(c,dict)
        m={int(i):v for i,v in c.items()}
        v=check(params(b0,b1,w0,w1),m)
        assert v < -F("1e-6"),(v,b0,b1,w0,w1)
        boxes+=1;score=max(score,v)
    for (l,h,w),tree in zip(bands,capture):
        assert l==edge and l<h and w<L
        volume+=(min(h,L)-max(l,q))*(L-max(w,q))
        edge=h
        visit(tree,l,h,w,F('4.89'))
    assert edge==F('4.89')
    print("a in [0.98,1.02], r=0.16999, partial coverage")
    print("ratio in (b,w)",volume/(L-q)**2,float(volume/(L-q)**2))
    print("PASS",boxes,"boxes. Max upper",score,float(score))
if __name__=="__main__":main()
