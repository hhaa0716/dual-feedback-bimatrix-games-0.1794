"""Exact checker of the large-slope exclusion for the auxiliary row."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import comb
import json

if not __debug__:
    raise RuntimeError("Run without -O.")
r=Q(16999,100000)
R=1-r
e=Q(1,10**8)
n=6
K=3060*3*10**12
SCALE=10**9
assert K%n==0

def inverse():
    # Converts five values at u=0,1/4,1/2,3/4,1 to degree-four Bernstein controls.
    mat=[]
    for i in range(5):
        u=Q(i,4)
        mat.append([comb(4,j)*u**j*(1-u)**(4-j) for j in range(5)]
                   +[Q(i==j) for j in range(5)])
    for i in range(5):
        mat[i]=[v/mat[i][i] for v in mat[i]]
        for j in range(5):
            if i!=j:
                mat[j]=[v-w*mat[j][i] for v,w in zip(mat[j],mat[i])]
    return [row[5:] for row in mat]
inv=inverse()

def density_and_cdf(weights,i,u):
    L,H=2*n*weights[i],2*n*weights[i+n]
    val=(1-u)*L+u*H
    return val, sum(weights[:i])+sum(weights[n:n+i])+u*(L+val)/(2*n)

def compute(row):
    b0,b1,g0,g1,d0,values=row
    assert 0<g1<=g0<=5000000 and b1>b0 and 0<d0<=44
    assert len(values)==4*n and min(values)>=0 and sum(values[:2*n])==SCALE
    vals=[Q(w,SCALE) for w in values]
    lam=sum(vals[2*n:])
    assert 0<lam<100
    B=(Q(b0,1000),Q(b1,1000))
    G=(Q(g0,10**7),Q(g1,10**7))
    assert lam*(Q(102,100)+max(B)*max(G))<=4
    mp=1-max(G)
    ymax=max(0,R-r/B[1]+e/B[0])
    xmax=max(0,R-r*B[0]+e)
    assert max(ymax,xmax)<=1
    controls=[]
    for i in range(n):
        tmp=[]
        for l in range(5):
            u=Q(l,4)
            t=(i+u)/n
            f,H=density_and_cdf(vals[:2*n],i,u)
            fp,F=density_and_cdf(vals[2*n:],i,u)
            S=H+t*f
            den=1-mp*t
            D=den**2
            tmp.append([f*D,S*D,(1+lam-S)*D,mp*(F+t*fp*den),fp*D])
        for j in range(5):
            coeff=[sum(v*w for v,w in zip(col,inv[j])) for col in zip(*tmp)]
            # The chord dominates 1/D on the interval.
            weight=((5-j)/(1-mp*i/n)**2+(1+j)/(1-mp*(i+1)/n)**2)/(30*n)
            controls.append((weight,*coeff))
    peak=None
    for a,b,g,theta in product((Q(98,100),Q(102,100)),B,G,(Q(10,d0),Q(0))):
        m=1-g
        z=r*(1+a)+g*r*(1+b)-g*R-b*g+r*(a+b*g)+theta*(a*g*r-R*(a+b*g))
        value=-r*(1+a+g)-lam*z+e*(1+lam*(1+g))
        for w,f,S,T,l1,l2 in controls:
            L=g*(a*l1+b*l2)
            U=f-m*S-theta*L
            V=a*m*T-L
            value+=w*max(0,U,V,U+ymax*V,xmax*U+V)
        assert value < -Q(1,10000),(b0,b1,value)
        if peak is None or peak<value:
            peak=value
    return peak

if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('cut.json').read_text())
    caps={204:44,400:40,600:36,1000:33,1400:31,1600:30,2200:31,
          2600:32,3200:34,3800:36,4300:37}
    last=204
    g=4400000
    maxima=[]
    for row in rows:
        b0,b1,g0,g1,d0,_=row
        assert b0==last and g0==g
        assert (g0-g1)*1000<=(b1-b0)*10**7
        assert d0==caps[max(key for key in caps if key<=b0)]
        assert all(not b0<key<b1 for key in caps)
        last=b1
        g=g1
        maxima.append(compute(row))
    assert last==4890 and g==2100000
    print(len(rows),'boxes, all passed. Worst upper bound',float(max(maxima)))
