"""Exact witness for a positive-width box at both r=.17 and r=.16999."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parent
r=F('.17'); R=1-r; q=r/R; c=F('.28'); n=4096
a=[F(1)-F('.001'),F(1)+F('.001')]
b=[F('1.8')+s*F('.0009') for s in [-1,1]]
z=[F('1.5')+s*F('.0009') for s in [-1,1]]
sigma=[F(5,9)+s*F('.0009') for s in [-1,1]]
g=[F('.2218'),F('.2238')]
H=[F(i,1000) for i in (38,137,145,150,79,52,66,180,38,115)]
pe=[(130,133)]*2+[(74,133)]+[(74,77)]*2+[(0,77)]+[(0,0)]*4
pe=[tuple(F(x,1000) for x in v) for v in pe]
assert sum(H)==1 and len(pe)==10 and all(0<=l<=h<=1 for l,h in pe)
with (root.parent/'frontier'/'mesh.txt').open() as f:
    assert f.readline().split()==['21','25','26']
    A,B,Z=[[F(x)/10**7 for x in f.readline().split()] for _ in range(3)]
    policy=[[[F(x)/10**7 for x in f.readline().split()] for j in B] for i in A]
for i,j in product(range(len(A)-1),range(len(B)-1)):
    l,h=max(A[i],a[0]),min(A[i+1],a[1])
    u,v=max(B[j],b[0]),min(B[j+1],b[1])
    if l>h or u>v:continue
    for x,y in product((l,h),(u,v)):
        tx=(x-A[i])/(A[i+1]-A[i]); ty=(y-B[j])/(B[j+1]-B[j])
        m,k0,k1=[sum([1-tx,tx][ii]*[1-ty,ty][jj]*policy[i+ii][j+jj][k]
                     for ii,jj in product(range(2),repeat=2)) for k in range(3)]
        assert g[0]<=1-m<=g[1]
        t0=0
        for mass,(low,high) in zip(H,pe):
            t1=t0+mass
            for L,U,w in [(0,F(960,3060),k0/m),(F(960,3060),F(1785,3060),k1/m),(F(1785,3060),1,F(0))]:
                if max(L,t0)<min(U,t1):assert low<=w<=high,(x,y,low,w,high)
            t0=t1
assert A[0]<=a[0]<a[1]<=A[-1] and B[0]<=b[0]<b[1]<=B[-1]
assert 3060*3*10**12%1000==0
T=json.loads((root/'focus.json').read_text())
assert len(T)==10 and all(len(t)==18 and all(type(v)==int and 0<=v<=10**10 for v in t) for t in T)
T=[[F(v,10**10) for v in t] for t in T]
zero=(F(0),F(0)); one=(F(1),F(0)); marked=(F(0),F(1))
# j,d,e,e',H_o,G
alpha=F('.1701');beta=F('.17005')
P=[(alpha,F('.819'))]+[(alpha,F(0))]*5
Wstar=[(F('.69'),F(0)),(F('.56'),F(0))]+[(F('.56'),F('.05'))]*2+[(F('.4'),F(0)),(F('.3878'),F('.9'))]
aux=[
    [one,marked,(F(0),F('.73')),zero,zero,zero],
    [zero,one,marked,zero,zero,zero],
    [zero,zero,one,marked,zero,zero],
    [zero,zero,marked,one,zero,zero],
    [zero,zero,zero,zero,one,marked],
    [marked,(F('.79'),F(0)),(F('.79'),F('.2')),(F('.79'),F('.2')),zero,one]
]
# Added columns S,D. A(S)<=alpha, P guarantees alpha. N(D)=1.
P.extend([(alpha,0),(alpha,F('.78'))])
Wstar.extend([(r,0),(F('.68'),F('.215'))])
for t in aux:t.extend([zero,(0,beta)])
aux.append([zero]*5+[(0,F('.9')),zero,(1,beta)])
def row(i,k,hit):
    vals=[(T[i][j+k],T[i][j+k+9]) for j in [0,3,6,6]]
    return vals+[(zero,marked)[hit] if k==0 else (F('.62')*hit,F(0)) if k==1 else (F('.85'),F(0)),
                 zero if k<2 else (F('.22'),F(1)), zero if k<2 else (r,0),
                  [(F('.65'),beta),(0,beta),(F('.89'),F('.215'))][k]]
C=range(8); I=range(10)
margin=F(1)
def check(d):
    global margin
    assert d>0,d
    margin=min(margin,d)
def column(t):
    assert t[7][1]>=beta and t[6][0]<=alpha
    for u,(X,Y) in enumerate(t):
        assert 0<=X<=1 and 0<=Y<=1
        check(2-q-X-Y)
        for s in [z,sigma,[F('4.8')],[F('4.8')],[F('1.5')],[F('2.5')],[F('.23')],[F(3)]][u]:
            assert q<=s<=1/q
            check(s*((alpha if u==6 else 1)-r)-r-Y-s*X+t[[1,2,3,2,5,0,7,5][u]][1])
def failure(x,v,s,M,orig=False):
    assert q<=s<=1/q
    for f,(X,Y) in enumerate(x):
        score=x[7][1] if orig and f in (6,7) else M
        delta=v[f][0]-X+s*(score-Y)-r*(1+s)
        assert delta>0,(f,delta,x,v)
        check(delta)
for t in [P,Wstar,*aux]:column(t)
assert all(aux[j][j][0]==1 for j in range(6)) and aux[6][7][0]==1
assert min(t[0] for t in P)==alpha
assert max(t[6][0] for t in [P,Wstar,*aux])==alpha
for j,k in enumerate([1,2,3,2,5,0,5]):failure(aux[j],aux[k],F(2),F(1))
failure(P,Wstar,c,F(0),True)
failure(Wstar,aux[5],F('2.6'),F('.9'))
for i,hit in product(I,[0,1]):
    u,v,w=[row(i,k,hit) for k in range(3)]
    for t in (u,v,w):column(t);assert t[6][0]<=r
    for s in b:failure(u,v,s,F(1))
    for k,t in enumerate([u,v]):
        assert t[2][1]>=max(F(1,n),*(x[1] for x in t[:4]))
        if i>0:assert row(i-1,k,hit)[2][1]>=t[2][1]
        failure(t,w,c,t[2][1],True)
        for h in (4,5):
            check(w[h][0]-t[h][0]-c*t[h][1]-r*(1+c))
    failure(w,aux[5],F('2.6'),F(1))
assert max(y for x,y in row(9,1,1))==beta and alpha>beta>r
print('Security values',alpha,beta)
print('All pointwise checks passed. Minimum slack',margin,float(margin))

from functools import cache
@cache
def mix(i,t,wt,f):
    if f==4:return wt*F('.62')/n,(1-wt)/n
    if f==5:return zero
    return tuple((1-wt)*p+wt*q for p,q in zip(row(i,0,0)[f],row(i,1,0)[f]))
# Direct checks for every first-window comparison with every cutoff.
fs=F(2);ms=F(2)
for i,f,k in product(I,C,I):
    if f>=4 and k:continue
    U=mix(max(i,k),0,F(0),f)[0]
    for slope in a:
        terms=[];scores=[]
        for t in I:
            co=[];ds=[]
            for wt in pe[t]:
                X,Y=mix(max(i,t,k),t,wt,f)
                ref=mix(t,t,wt,0)[1]
                co.append(slope*(ref-Y)-X)
                ds.append(ref-Y)
            terms.append(H[t]*min(co));scores.append(H[t]*min(ds))
        for gamma in g:
            gap=gamma*(P[0][1]-P[f][1])
            ms=min(ms,gap+(1-gamma)*sum(scores))
            fs=min(fs,U-gamma*P[f][0]+slope*gap+(1-gamma)*sum(terms)-r*(1+slope))
assert fs>F('.0001') and ms>=0,(fs,ms)
print('All cutoffs. Minimum first-test slack',fs,float(fs),'BR slack',ms)
print('PASS static obstruction only; no realizable history asserted.')

# Dominance on each raw source, simultaneously for all cutoff columns.
dom=min(row(i,2,hit)[f][0]-row(i,k,hit)[f][0]
        for i,k,hit,f in product(I,[0,1],[0,1],C))
assert dom>=r
print('Excluded by dual optimality. Pointwise dominance gap',dom)