"""Exact Lebesgue fractions on [r/R,R/r]^4 and its central slab."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from collections import defaultdict
import csv
if not __debug__:raise RuntimeError("assertions required")
home=Path(__file__).resolve().parent
Q=10**7
p=16999
s=100000-p
unit=p*s*Q
low=p*p*Q
high=s*s*Q
length=high-low
@cache
def clip(x):
    return min(high,max(low,x*p*s))
with open(home/'mesh.txt') as f:
    f.readline()
    grid=list(map(int,f.readline().split()))
from bisect import bisect_right
N=len(grid)-1
sizes=[(clip(y)-clip(x))*length**3 for x,y in zip(grid,grid[1:])]
totals=[[0]*3 for _ in range(N)]
project=[0]*N
incomplete=defaultdict(int)
unresolved_example=[]
with open(home/'slabs.txt') as f:
    for line in f:
        flag,l,h,x,y,u,v,z,t=map(int,line.split())
        assert flag in [0,1,2] and l<h and x<y and u<v and z<t
        i=bisect_right(grid,x)-1
        assert y<=grid[i+1] and (flag!=2 or i==8)
        vol3=(clip(y)-clip(x))*(clip(v)-clip(u))*(clip(t)-clip(z))
        vol=vol3*(clip(h)-clip(l))
        totals[i][flag]+=vol
        if flag==1:project[i]+=vol
        if i==8 and flag!=1:
            incomplete[(x,y,u,v,z,t)]+=vol*(flag==2)
            if flag==0 and x<=10**7<y and u<=18000000<v and z<=15000000<t and l*9<=50000000<9*h:
                unresolved_example.append((x,y,u,v,z,t,l,h))
for (x,y,u,v,z,t),vol in incomplete.items():
    vol3=(clip(y)-clip(x))*(clip(v)-clip(u))*(clip(t)-clip(z))
    if vol==vol3*length:project[8]+=vol
assert sum(sizes)==length**4
def report(label,t,d,proj):
    assert sum(t)==d and t[1]<=proj<=t[1]+t[2]<=d
    out=[F(u,d) for u in [t[1],proj,t[1]+t[2]]]
    print(label,' | '.join(f'{float(v)*100:.9f}%' for v in out))
    return [label,*out]
print('interval, initial, all sigma certified, four-dimensional volume')
with open(home/'coverage.csv','w',newline='') as g:
    w=csv.writer(g)
    w.writerow(['a interval','initial','all sigma certified','4D certified'])
    w.writerow(report('all',[sum(z) for z in zip(*totals)],sum(sizes),sum(project)))
    for i,(x,y) in enumerate(zip(grid,grid[1:])):
        w.writerow(report(f'[{F(clip(x),unit)},{F(clip(y),unit)}]',totals[i],sizes[i],project[i]))
print('open example(s) in units of 1e-7',unresolved_example)
print('PARTIAL ONLY')