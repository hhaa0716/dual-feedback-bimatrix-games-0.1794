"""Exact constants and continuity of the two-band forecast on the whole mesh."""
from fractions import Fraction as F
from pathlib import Path
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
import sys
root = Path(__file__).resolve().parent
area = len(sys.argv)>1 and sys.argv[1]=="frontier"
r = F(16999 if area else 17765,100000)
T = F(".824") if area else F(".799")
R=1-r
q,L=r/R,R/r
Q=10**7
with (root/('frontier' if area else 'general')/'mesh.txt').open() as f:
    sizes=list(map(int,f.readline().split()))
    axes=[list(map(int,f.readline().split())) for _ in sizes]
    assert sizes==[21,25,26]
    for n,axis in zip(sizes,axes):
        assert n==len(axis) and F(axis[0],Q)<=q<L<=F(axis[-1],Q)
        assert all(u<v for u,v in zip(axis,axis[1:]))
    a,b,z=axes
    P=[[tuple(map(int,f.readline().split())) for _ in b] for _ in a]
    assert all(len(x)==3 and 0<=min(x[1:])<=max(x[1:])<=x[0]<=Q and 2*x[0]>=Q
               for row in P for x in row)
    for _ in range(len(a)*len(b)*len(z)):
        g=list(map(int,f.readline().split()))
        assert len(g)==44 and sum(g)==10**8 and min(g)>=0
    assert not f.read().strip()
lip=[]
for k in range(3):
    da=max(F(abs(P[i+1][j][k]-P[i][j][k]),a[i+1]-a[i])
           for i in range(len(a)-1) for j in range(len(b)))
    db=max(F(abs(P[i][j+1][k]-P[i][j][k]),b[j+1]-b[j])
           for i in range(len(a)) for j in range(len(b)-1))
    lip.append(da+db)
print('r, q, L',r,q,L)
print('Lipschitz constants for m,c0,c1:',*[float(x) for x in lip])
assert lip[0]+max(lip[1:])<2
assert 2*r+min(q*(T-R),L*(T-R)) > r+F(".06")
assert (1-2*r)*F("1.4")-r < T+F(".001")
assert 2+F(1,2)*(1000+5) < 510
eta=F("1e-11")
epsilon=F("1e-14")
d=F("1e-22")  # (D+1)*Delta <= d
K=3060*3*10**12
B=10**14
N=10**21
assert L<5 and r*(1+L)==1 and K%3060==0
interp=F(4,N)*(1+2*L)
freeze=interp+2*d+4*510*d*(1+L)
e=F(1,10**16)
assert 8*F(1,N)<e and interp<e
assert freeze<epsilon
budget=epsilon+7*eta+1000*(epsilon+eta)+2200*e+L*(2*eta+2*e+510*d)+(1+L)*(F(1,B)+F(1,K))
assert budget<F("1.1e-8")<F("1e-6")
assert -F("2e-6")+F(100,10**12)<-F("1e-6")
print('score gain at least',float(r+min(q*(T-R),L*(T-R))))
print('Dynamic error <=',float(budget))
print("PASS (constants only)")
