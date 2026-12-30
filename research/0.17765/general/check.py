"""Recompute the widened dual problem by exact rational arithmetic on small boxes.
Run with python general/check.py. C++ compiler g++ required.
"""
from pathlib import Path
from fractions import Fraction as F
from subprocess import run
import bisect, os
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
os.environ['OMP_NUM_THREADS']='1'
root = Path(__file__).resolve().parent
joint = root
r=F(17765,100000)
R=1-r
Q=10**7
K=3060
D=10**8
T=[F(k,K) for k in (0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060)]
with (joint/'mesh.txt').open() as f:
    na,nb,nz=map(int,f.readline().split())
    A,B,Z=([F(int(v),Q) for v in f.readline().split()] for _ in range(3))
    coeff = [[tuple(F(int(v),Q) for v in f.readline().split()) for j in B] for i in A]
src=(joint/'multi.cpp').read_text(encoding='utf-8').split('int main(int argc')[0]
src=src.replace('#include "simplex.h"','#include "simplex.h"').replace('// Recompute lambda^T rhs',r"""for(auto x:lam) cout<<x<<' ';cout<<'\n';
        // Recompute lambda^T rhs""")
src+=r'''
int main(int argc,char **argv){
  check_inversion();read_mesh("mesh.txt");
  Box b;Coord cell{};
  for(int j=0;j<3;j++){
    b.lo[j]=atoll(argv[j*2+1]);b.hi[j]=atoll(argv[j*2+2]);
    cell[j]=upper_bound(grid[j].begin(),grid[j].end(),b.lo[j])-grid[j].begin()-1;
    assert(b.hi[j]<=grid[j][cell[j]+1]);
  }
  Int lo=atoll(argv[7]),hi=atoll(argv[8]);
  auto g=propose(b,cell,lo,hi);
  for(auto x:g)cout<<x<<' ';cout<<'\n';
  Log t;
  assert(verify(b,cell,g,t,lo,hi));
  cout<<decimal(t.worst)<<' '<<decimal(den)<<'\n';
}
'''
(root/'trace.cpp').write_text(src,encoding='utf-8')
run(['g++','-O2','-std=c++17','-ftrapv','-DTESTR=17765','trace.cpp','-o','trace.exe'],cwd=root,check=True)

def combine(weights,vec):
    return tuple(sum(w*x for w,x in zip(weights,col)) for col in zip(*vec))

def interp(v,a,b):
    x=(v-a)/(b-a)
    assert 0<=x<=1
    return 1-x,x

def time_sample(a,b,indices,mass,cap):
    # Based on bilateral17/general/audit_tight.py.
    i,j=indices
    u=interp(a,A[i],A[i+1])
    v=interp(b,B[j],B[j+1])
    m,c0,c1=combine(u,[combine(v,row[j:j+2]) for row in coeff[i:i+2]])
    result=[]
    for tix,(lo,hi) in enumerate(zip(T,T[1:])):
        h=hi-lo
        c=c0 if tix==0 else c1 if tix<4 else 0
        for x in (F(0),F(1,2),F(1)):
            t=lo+h*x
            L=c0*min(t,T[1])+c1*max(0,min(t,T[4])-T[1])
            for e in range(2):
                start=22*e
                l=2*mass[start+tix]/h
                w=2*mass[start+tix+11]/h
                g=(1-x)*l+x*w
                G=sum(mass[start:start+tix])+sum(mass[start+11:start+11+tix])+h*x*(g+l)/2
                d=G+t*g
                col=1-e
                X=g-m*d
                Y=a*m*(col-d)
                Xp=-(L*g+c*G)
                Yp=a*(c*col+Xp)
                result.extend(h*w for w in (X-Xp,Y-Yp,Xp,Yp))
    result.append(a*(1-m)*cap*sum(mass[22:])-r*(2-m+a))
    return result

def audit(box):
    lines=run([str(root/'trace.exe')]+list(map(str,box)),cwd=joint,check=True,capture_output=True,text=True).stdout.splitlines()
    a0,a1,b0,b1,z0,z1,t0,t1=[F(v,Q) for v in box]
    mass=[F(int(x),D) for x in lines[0].split()]
    assert len(mass)==44 and min(mass)>=0 and sum(mass)==1
    i0,j0=bisect.bisect_right(A,a0)-1,bisect.bisect_right(B,b0)-1
    p,s,t=R*b1+r*b0,R*z1+r*z0,R*t1+r*t0
    rows=[
        [1,p,-1,0,0,0,0,0],
        [0,0,0,0,1,p,-1,0],
        [s,1,0,0,0,-1,0,0],
        [0,0,s,1,0,0,0,-1],
        [0,0,1,1,0,0,0,0],
        [0,0,0,0,0,0,1,1],
        [0,0,0,0,t,1,0,0],
        [0,0,0,0,0,0,t,1]]
    rhs=[R*b1-r]*2+[R*z1-r]*2+[2-F(int(Q*r/R),Q)]*2+[R*(1+t1)]*2
    cap=min(1,(1-2*r)*z1-r)
    w=sum(mass[22:])
    extra=max(0, (r+F('.06')+a1*max(0,cap-F('.80')))*w-F('.06'))*F(1,2) if z1>F('1.2') else F(0)
    cap=min(F('.80'),cap)
    assert len(lines)==2+33*6
    cert=[tuple(F(int(x),12*K*D) for x in line.split()) for line in lines[1:-1]]
    assert all(len(v)==8 and 0<=min(v)<=max(v)<=100 for v in cert)
    inv=[[1,0,0],[-F(1,2),2,-F(1,2)],[0,0,1]]
    worst=F(-99)
    used_extra=0
    for j,b in enumerate([b0,b1]):
        samples=[time_sample(a,b,(i0,j0),mass,cap) for a in [a0,(a0+a1)/2,a1]]
        for i in range(3):
            data=combine(inv[i],samples)
            total=data[-1]+extra
            cost=0
            for k in range(11):
                blk=[data[t:t+8] for t in range(24*k,24*k+24,8)]
                for o in range(3):
                    v=cert[33*(2*i+j)+3*k+o]
                    cost+=sum(v[:2])
                    used_extra+=int(sum(v[6:])>0)
                    target=combine(inv[o],blk)
                    used=combine(v,rows)
                    ub=sum(x*y for x,y in zip(v,rhs))+sum(max(0,x-y) for x,y in zip(target,used))
                    total+=ub/3
            assert cost<=3*1000
            worst=max(worst,total)
    cpp=F(*map(int,lines[-1].split()))
    print('Box',box,'exact',float(worst),'rounding gap',float(cpp-worst),'extra rows active in',used_extra,'/198')
    assert worst<=cpp<F('-2e-6')
    assert cpp-worst<F("1e-11")
for t0,t1 in [(5550000,5560000),(8980000,9020000),(46270000,46310000),(2120000,2165000)]:
    audit([10000000,10002500,18000000,18002000,15160000,15162000,t0,t1])
audit([10100000,10200000,18000000,18250000,14900000,15030000,5405405,6190208])
print('PASS spot checks only')
