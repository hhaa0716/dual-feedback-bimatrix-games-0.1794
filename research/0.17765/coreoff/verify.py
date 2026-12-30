"""Score-bound verifier. Optional argument: the full frontier mesh."""
from fractions import Fraction as Q
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError("Do not use -O")
core=json.loads(Path(__file__).with_name("core.json").read_text())
if len(sys.argv)>1:
    with Path(sys.argv[1]).open() as f:
        dimensions=list(map(int,f.readline().split()))
        xs,ys,zs=[list(map(int,f.readline().split())) for _ in range(3)]
        data=[[list(map(int,f.readline().split())) for _ in ys] for _ in xs]
    assert [xs[8:10],ys,data[8:10]]==core
    print("Matches frontier mesh.")
A,B,P=core
assert A==[9800000,10200000] and len(B)==25 and len(P)==2 and all(len(v)==len(B) for v in P)
assert all(l<h for l,h in zip(B,B[1:]))
U=10**7
r=Q('0.16999')
q=r/(1-r)
a0,a1=[Q(t,U) for t in A]
assert Q(B[0],U)<=q<1/q<=Q(B[-1],U)
eps=Q('1e-8')
t0,t1=Q(960,3060),Q(825,3060)
def parameters(cell):
    m,c,d=(Q(z,U) for z in cell)
    assert 0<=c<=m<1 and 0<=d<=m and m>=Q(1,2)
    gamma=1-m
    C=c*t0+d*t1
    return gamma,C,gamma+C


def extrema(l,h):
    # Bernstein controls of numerator and denominator, bi-degree (1,2).
    result=[]
    for i,(u,v) in enumerate(zip(B,B[1:])):
        W,Z=Q(u,U),Q(v,U)
        if Z<=l or W>=h:continue
        b0,b1=max(W,l),min(Z,h)
        for a,p in zip((a0,a1),P):
            gl,_,tl=parameters(p[i])
            gh,_,th=parameters(p[i+1])
            def values(b):
                d=(b-W)/(Z-W)
                g=gl+d*(gh-gl)
                t=tl+d*(th-tl)
                return [(1+a)*r-t-eps, a, (1+a)*r+t*(1+b)*r-g-(1+t)*eps, a+b*t, b*g]
            left,mid,right=map(values,[b0,(b0+b1)/2,b1])
            central=[2*m-(l+r)/2 for l,m,r in zip(left,mid,right)]
            for P1,P2,P3,P4,P5 in [left,central,right]:
                assert P2>0 and P4>0
                result.append([P1/P2,P3/P4,P5/P4])
    return tuple(map(min,zip(*result)))
if __name__=="__main__":
    for l,h in [(".204","4.89"),("1","3"),("1.6","2")]:
        out=extrema(Q(l),Q(h))
        print('Bernstein',l,h,*out,*(float(x) for x in out))

        floor={
         ".204":("-0.047944","0.143140","0.032740"),
         "1":("0.049717","0.146208","0.149497"),
         "1.6":("0.064472","0.161221","0.245695")}[l]
        assert all(value>=Q(low) for value,low in zip(out,floor))
    eta=Q("1e-11")
    ep=Q("1e-14")
    K=3060*3*10**12
    osc=Q(1,10**14)+Q(1,K)
    assert ep+7*eta+2*a1*eta+(1+a1)*osc<eps
    assert ep+eta<eps
    print("PASS: score estimates only.")
