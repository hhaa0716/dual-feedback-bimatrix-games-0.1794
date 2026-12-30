"""Exact cross-window obstruction. Uses Python 3.10+ only."""
from fractions import Fraction as F
from pathlib import Path
import json
r=F(17,100)
R=1-r
q=r/R
a=F(1)
c=F(206,1000)
N=4096
b2=F('2.6')
scale=10**10
H=tuple(F(i,1000) for i in (38,137,145,150,79,52,66,180,38,115))
cols=range(3)
blocks=range(len(H))
K=range(3)
eps=F(1,100000)
cases={
    'core':tuple(map(F,('1.8','1.5','.819','.15','.15','0','.235'))),
    'tiers':tuple(map(F,('1.8','1.5','.819','.135','.09','0','1'))),
    'broad':tuple(map(F,('2.6','4.88','.79','1','1','0','1')))
}
def aux(b,z,cap):
    # Here and below, first three columns j,d,e followed by H and G.
    free=(F(0),F(0))
    one=(F(1),F(0))
    marked=(F(0),F(1))
    A=[(r,cap)]+[(r,F(0))]*4
    B=[(F('.56'),F(0))]*3+[(F('.38'),F(0)),(F('.38'),F('.9'))]
    data=[
        A,B,
        [one,marked,free,free,free],
        [free,one,marked,free,free],
        [free,marked,one,free,free],
        [free,free,free,one,marked],
        [marked,(F('.79'),F(0)),(F('.79'),F(0)),free,one]
    ]
    for e in range(5):
        assert max(row[e][0] for row in data)==1
        assert A[e][0]+c*A[e][1]-B[e][0]<-r*(1+c)
    for e,f in enumerate([1,2,1,4,0]):
        for j in range(5):
            X,Y=data[e+2][j]
            assert X+2*Y-data[f+2][j][0]<2*R-r
    for j in range(5):
        X,Y=B[j]
        assert X+b2*Y-data[6][j][0]<b2*F('.9')-r*(1+b2)
    for row in data:
        for e,(s,f) in enumerate(zip([z,F('4.8'),F('4.8'),F('1.5'),F('2.5')],[1,2,1,4,0])):
            X,Y=row[e]
            assert X+Y<2-q and Y+s*X-row[f][1] < s*R-r
    assert q<c<b<1/q and q<z<1/q and q<F('1.5')<F('2.5')<F('4.8')<1/q
    # Hidden columns H_o and G. The H_o payments for unmatched origins vanish on U and V.
    for hit in (0,1):
        for edge in (0,1):
            if edge:
                U=(0,0);V=(0,0);W=(F('.22'),F(1))
                t=F('2.5')
            else:
                U=(0,hit);V=(F('.62')*hit,0);W=(F('.85'),0)
                t=F('1.5')
            assert U[0]+b*U[1]-V[0]<b*R-r
            for P in [U,V]:
                assert P[0]+c*P[1]-W[0]<-r*(1+c)
                assert P[1]+t*P[0]<t*R-r
            assert W[0]+b2*W[1]-edge<b2*R-r
            assert W[1]+t*W[0]-int(not edge)<t*R-r
            assert max(sum(P) for P in (U,V,W))<2-q
def knot(spec,row):
    b,z,cap,hi,lo,_,_=spec
    bound=[hi if t<3 else lo for t in blocks]
    g=F(row[0])
    assert 0<=g<=1 and len(row)==1+len(H)
    data=row[1:]
    assert all(len(t)==18 and all(type(x)==int and 0<=x<=scale for x in t) for t in data)
    table=[[F(x,scale) for x in t] for t in data]
    def X(e,i,k):return table[i][3*e+k]
    def Y(e,i,k):return table[i][9+3*e+k]
    for i in blocks:
        for k in (0,1):
            assert Y(2,i,k)>=F(1,N)
            if i>0:
                for e in (0,2):
                    assert Y(e,i,k)<=Y(e,i-1,k)
        for e,(t,f) in enumerate(zip([z,F('4.8'),F('4.8')],[1,2,1])):
            for k in K:
                assert X(e,i,k)+Y(e,i,k)<2-q
                assert Y(e,i,k)+t*X(e,i,k)-Y(f,i,k)<t*R-r
            assert X(e,i,2)+b2*Y(e,i,2)-F('.79')*int(e>0)<b2*R-r
            assert X(e,i,0)+b*Y(e,i,0)-X(e,i,1)<b*R-r
            for k in (0,1):
                assert Y(e,i,k)<=Y(2,i,k)
                assert X(e,i,k)+c*Y(e,i,k)-X(e,i,2)<c*Y(2,i,k)-r*(1+c)
    # Affine part plus (1-gamma) times a concave minimum.
    fvals=[];comparisons=[]
    def dot(H,H2):return sum(w*v for w,v in zip(H,H2))
    for e in cols:
        for i in blocks:
            fs=[];vs=[]
            for t in blocks:
                j=max(i,t)
                f0=[];v0=[]
                for w in [0,bound[t]]:
                    v=dot([1-w,w],[Y(0,t,k)-Y(e,j,k) for k in (0,1)])
                    m=dot([1-w,w],[X(e,j,k) for k in (0,1)])
                    f0.append(a*v-m);v0.append(v)
                fs.append(min(f0));vs.append(min(v0))
            fvals.append((X(e,i,0)-r*(1+a+g)+a*g*cap*int(e!=0),dot(H,fs)))
            comparisons.append((g*cap*int(e!=0),dot(H,vs)))
    # Hidden comparisons H_o; the same bound works for G.
    sm=dot(H,[min(Y(0,t,0),(1-bound[t])*Y(0,t,0)+bound[t]*Y(0,t,1)) for t in blocks])
    fvals.append((a*g*cap-r*(1+a+g)-(1+a)/N,a*sm))
    comparisons.append((g*cap-F(1,N),sm))
    return g,fvals,comparisons
def controls(a,b):
    gl,gh=a[0],b[0]
    assert gl<gh
    def sub(p,q):
        out=[]
        for (u,x),(v,y) in zip(p,q):
            out.extend((u+(1-gl)*x,(u+v+(1-gl)*y+(1-gh)*x)/2,v+(1-gh)*y))
        return min(out)
    return sub(a[1],b[1]),sub(a[2],b[2])
def main():
    if not __debug__:raise RuntimeError("Assertions required")
    assert sum(H)==1 and sum(H[:3])==F('.32') and all(x>0 for x in H)
    data=json.loads(Path(__file__).with_name('profiles.json').read_text())
    for label,spec in cases.items():
        b,z,cap,hi,lo,gl,gh=spec
        aux(b,z,cap)
        items=[knot(spec,x) for x in data[label]]
        assert items[0][0]==gl and items[-1][0]==gh
        certs=[controls(u,v) for u,v in zip(items,items[1:])]
        f=min(x[0] for x in certs);comp=min(x[1] for x in certs)
        print(label,'a,b,z',a,b,z,'theta up to',hi,lo,'gamma in',gl,gh)
        print(len(certs),'intervals, lower bound',f,float(f),'BR consistency slack',comp)
        floor={'core':'0.00022883','tiers':'0.00009813','broad':'0.00041562'}[label]
        assert f>F(floor)>F('0.00009') and comp>=0
    print('PASS for static cross-window obstructions only.')
if __name__=='__main__': main()
