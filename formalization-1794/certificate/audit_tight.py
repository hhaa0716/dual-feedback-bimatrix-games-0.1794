"""Independent Fraction reconstruction of the tightest leaf, using evaluations
at equally spaced points and inversion of Bernstein matrices. No C++ bindings."""
from fractions import Fraction as F
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Please run with assertions enabled")
r=F(897,5000)
R=1-r
T=[F(t,3060) for t in (0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060)]
t0=F(7,12)
X=[F(x,1000) for x in (220,450,650,800,900,1000,1150,1400,1700,2000,2500,3500,4600)]
Y=[F(x,1000) for x in (260,205,140,115,95,86,78,68,61,55,50,41,31)]
def theta(b):
    if b<=X[0]:
        return Y[0]
    i=next(j for j in range(1,len(X)) if b<=X[j])
    return Y[i-1]+(b-X[i-1])*(Y[i]-Y[i-1])/(X[i]-X[i-1])

def inverse(n):
    mat=[]
    for i in range(n+1):
        x=F(i,n)
        row=[comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1)]
        mat.append(row+[F(i==j) for j in range(n+1)])
    for i in range(n+1):
        mat[i]=[u/mat[i][i] for u in mat[i]]
        for j in range(n+1):
            if j!=i:
                mat[j]=[u-mat[j][i]*v for u,v in zip(mat[j],mat[i])]
    return [row[n+1:] for row in mat]
Q2,Q3=inverse(2),inverse(3)
def combine(weights,values):
    return tuple(sum(w*v for w,v in zip(weights,column)) for column in zip(*values))

def unclip(a,b):
    return F('.25')+F('.162')*(a-1)+F('.021')*(min(b,F('1.8'))-1)

def sample(a,b,regime,mass,cap):
    gamma=(unclip(a,b),F('.16'),F('.405'))[regime]
    m=1-gamma
    th=theta(b)*min(F('1.3'),a+F('.05'))
    res=[]
    for i in range(11):
        h=T[i+1]-T[i]
        for x in (F(0),F(1,2),F(1)):
            t=T[i]+h*x
            u=th if i<4 else 0
            H=th*min(t,t0)
            for j in range(2):
                k=22*j
                gl=mass[k+i]*2/h
                gr=mass[k+i+11]*2/h
                g=gl+(gr-gl)*x
                G=sum(mass[k:k+i])+sum(mass[k+11:k+11+i])+x*h*(gl+g)/2
                X=((1-m*t)*g-m*G)
                Y=a*m*(1-j-G-t*g)
                d=-m*(u*G+g*H)
                e=a*m*(u*(1-j-G)-g*H)
                res.extend(h*v for v in (X-d,Y-e,d,e))
    res.append(a*gamma*cap*sum(mass[22:])-r*(1+gamma+a))
    return res

def test():
    lines=Path(__file__).with_name('tight.txt').read_text().splitlines()
    a0,a1,b0,b1,z0,z1=[F(int(x),10**7) for x in lines[0].split()]
    mass=[F(int(x),10**8) for x in lines[1].split()]
    print("a, b, z box",*[float(x) for x in (a0,a1,b0,b1,z0,z1)])
    assert len(mass)==44 and min(mass)>=0 and sum(mass)==1
    assert not a0<F('1.25')<a1 and all(not b0<x<b1 for x in X+[F('1.8')])
    B,C=R*b1+r*b0,R*z1+r*z0
    rows=[
        [1,B,-1,0,0,0,0,0],
        [0,0,0,0,1,B,-1,0],
        [C,1,0,0,0,-1,0,0],
        [0,0,C,1,0,0,0,-1],
        [0,0,1,1,0,0,0,0],
        [0,0,0,0,0,0,1,1]]
    rhs=[R*b1-r]*2+[R*z1-r]*2+[2-F('.218')]*2
    cap=min(1,(1-2*r)*z1-r)
    cert={}
    for line in lines[2:]:
        regime,i,j,*v=map(int,line.split())
        assert len(v)==33*6 and min(v)>=0
        cert[regime,i,j]=[F(u,12*3060*10**8) for u in v]
    regimes=[]
    if unclip(a0,b0)<=F('.405') and unclip(a1,b1)>=F('.16'): regimes.append(0)
    if unclip(a0,b0)<=F('.16'): regimes.append(1)
    if unclip(a1,b1)>=F('.405'): regimes.append(2)
    worst=F(-100)
    for regime in regimes:
        samples=[[sample(a0+(a1-a0)*i/3,b0+(b1-b0)*j/2,regime,mass,cap)
                  for j in range(3)] for i in range(4)]
        for i in range(4):
            for j in range(3):
                lam=cert[regime,i,j]
                data=combine(Q3[i],[combine(Q2[j],block) for block in samples])
                total=data[-1]
                for k in range(11):
                    blk=[data[t:t+8] for t in range(24*k,24*k+24,8)]
                    for o in range(3):
                        pos=6*(3*k+o)
                        v=lam[pos:pos+6]
                        assert v[0]+v[1]<=1000*(T[k+1]-T[k])
                        target=combine(Q2[o],blk)
                        used=combine(v,rows)
                        ub=sum(x*y for x,y in zip(v,rhs))+sum(max(0,x-y) for x,y in zip(target,used))
                        total+=ub/3
                worst=max(worst,total)
    print("independent unrounded upper bound",worst,float(worst))
    assert worst<F('-0.000001')
    print("PASS (one leaf)")
if __name__=='__main__':
    test()
