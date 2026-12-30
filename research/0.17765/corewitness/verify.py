"""Exact witness for the static cross-history LP. Python standard library only."""
from fractions import Fraction as F
from pathlib import Path
import json

if not __debug__:raise RuntimeError('assertions required')
r=F('.17'); q=r/(1-r)
cap=F('.79'); safety=r+F('.00001')
gs=tuple(range(210,251,5))
h=[F(x,1000) for x in (200,180,100,80,60,60,60,60,200)]
n=len(h); E=4+2*n; rows=4*n+E+1
I=range(n); J=range(E)
scale=10**9
A=list(map(F,('.98','1','1.02')))
B=list(map(F,('1.78','1.82')))
Z=list(map(F,('4.80','4.88')))
T=F('4.88'); tol=F('0.00001')
def successor(e):return e+1 if e<2 else e^1
def test_slope(e):
    if e==0:return Z
    if e==1:return [T]
    if e>=E-2:return [F(3)]
    return [F('1.8') if e%2 else F('1.6')]
def H(k,i):return 2+2*i+k

def parse(row,abox,checks):
    g,X,Y=row
    assert type(g)==int
    gamma=F(g,1000)
    for table in (X,Y):
        assert len(table)==E and all(len(v)==3 for v in table)
        assert all(len(u)==n for v in table for u in v)
        assert all(type(x)==int and 0<=x<=scale for v in table for u in v for x in u)
    # transpose and complete the auxiliary rows
    def complete(table,kind):
        result=[[F(table[e][k][i],scale) for e in J] for k in range(3) for i in I]
        for i in I:
            t=result[2*n+i].copy()
            t[-1],t[-2]=t[-2],t[-1]
            result.append(t)
        result.extend([[F(int(e==(successor(j) if kind else j))) for e in J] for j in J])
        result.append([cap*int(e==0) if kind else safety for e in J])
        return result
    X=complete(X,0);Y=complete(Y,1)
    assert len(X)==len(Y)==rows
    U=[max(y) for y in Y]
    for k in (0,1):
        for i in I:
            assert Y[k*n+i][H(k,i)]==U[k*n+i]
            for t in range(i):
                assert Y[k*n+t][0]>=Y[k*n+i][0]
                assert U[k*n+t]>=Y[k*n+t][H(k,i)]>=U[k*n+i]
    # All pure-row tests, including the two extra cyclic rows at every window.
    for j in range(rows):
        if j<n:nxt=j+n; slopes=B
        elif j<2*n:nxt=j+n;slopes=[F(2)]
        elif j<3*n:nxt=j+n;slopes=[T]
        elif j<4*n:nxt=j-n;slopes=[T]
        elif j<4*n+E:nxt=4*n+successor(j-4*n);slopes=[F(2)]
        else:nxt=4*n;slopes=[F(2)]
        for e in J:
            assert X[j][e]+Y[j][e]<2-q
            for b in slopes:
                assert q<b<1/q
                assert X[nxt][e]-X[j][e]+b*(U[j]-Y[j][e])-r*(1+b)>tol
    # One fixed response column per input column over ALL rows.
    for e in J:
        N=max(x[e] for x in X)
        assert N==1 and X[4*n+e][e]==1
        for z in test_slope(e):
            assert q<z<1/q
            for j in range(rows):
                assert Y[j][successor(e)]-Y[j][e]+z*(N-X[j][e])-r*(1+z)>tol
    # Also recheck mixed rows against the same mixture of two columns.
    t=F('.05')
    Ay=[(1-t)*x[0]+t*x[1] for x in X]
    for index,tu in ((1,F('.65')),(2,F('.55'))):
        Yx=[(1-tu)*Y[0][e]+tu*Y[n+index][e] for e in J]
        f1=max(Ay)-(1-tu)*Ay[0]-tu*Ay[n+index]
        f2=max(Yx)-(1-t)*Yx[0]-t*Yx[1]
        if index==1:checks[0].append(max(f1,f2))
        else:checks[1].append((1-r)*max(f1,f2)+r*min(f1,f2))
    # Each affine part plus (1-gamma) times a concave part.
    constraints=[];scores=[]
    for e in J:
        c=0 if e==0 else cap
        for i in I:
            for a in abox:
                part=X[i][e]-r*(1+a)-gamma*safety+a*gamma*c
                total=F()
                for t in I:
                    u=max(t,i)
                    total+=h[t]*min(a*Y[k+t][0]-X[k+u][e]-a*Y[k+u][e] for k in (0,n))
                constraints.append((part,total))
            if e:
                total=sum(h[t]*min(Y[k+t][0]-Y[k+max(i,t)][e] for k in (0,n)) for t in I)
                scores.append((gamma*c,total))
    return gamma,constraints,scores

def envelope(x,y,ix):
    g=x[0];h=y[0]
    assert g<h and len(x[ix])==len(y[ix])
    for (A,U),(B,V) in zip(x[ix],y[ix]):
        lo=A+(1-g)*U
        mid=(A+B+(1-g)*V+(1-h)*U)/2
        hi=B+(1-h)*V
        yield lo
        yield (lo+mid)/2
        yield (lo+2*mid+hi)/4
        yield (mid+hi)/2
        yield hi

def main():
    assert sum(h)==1 and 3060*3*10**12%1000==0
    data=json.loads(Path(__file__).with_name('witness.json').read_text(encoding='utf-8'))
    assert len(data)==2
    checks=[[],[]]
    for bidx,block in enumerate(data):
        assert tuple(row[0] for row in block)==gs
        abox=A[bidx:bidx+2]
        out=[parse(row,abox,checks) for row in block]
        print('a',*abox,'rows',rows,'columns',E,'gamma partitions',len(out)-1)
        for j,name in ((1,'objective'),(2,'scores')):
            vals=[t for x,y in zip(out,out[1:]) for t in envelope(x,y,j)]
            print(name,len(vals),min(vals),float(min(vals)))
            assert min(vals)>tol
    for values,limit in zip(checks,(F('.159'),F('.143'))):
        print('cross-origin mixed retest',max(values),float(max(values)))
        assert max(values)<limit
    print('PASS. Upper-score static model, not a game lower bound.')
if __name__=='__main__':main()
