from fast import *
import os,sys,concurrent.futures as cf
from pathlib import Path
import warnings
warnings.filterwarnings('ignore')
r=float(sys.argv[1]) if len(sys.argv)>1 else .1785
def rule(a,b):
 g,t=policy(a,b)
 beta=np.array([.21,.45,.65,.8,.90,1.,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,1.9,2.,2.25,2.5,2.75,3.,3.5,4.7])
 delta=np.array([60,60,60,58,60,57,55,49,39,33,32,32,32,34,32,33,31,24,22,13,0,0])/1000
 early=np.array([250,250,220,186,184,163,149,129,106,90,80,71,66,62,56,54,47,39,32,22,8,0])/1000
 late=np.array([80,80,72,59,63,59,52,42,29,23,18,15,12,10,8,7,3,0,-5,-9,-10,0])/1000
 val=lambda u:np.interp(b,beta,u)
 m=1-g+val(delta)
 A=np.clip(a,.7,1.3)
 t0=t+val(early)*(1-.55*(A-1))
 t1=max(0,t+val(late)-.035*(A-1))
 d=np.array([0,0,0,0,0,0,0,-2,-1,3,7,9,10,10,9,7,2,0,-4,-6,-6,-6])/1000
 e=np.array([0,0,0,0,0,0,0,-3,-4,-1,4,6,7,7,6,5,3,-1,-4,-5,-4,-3])/1000
 s=val(e)
 return np.array([m+val(d),m*t0+s,m*t1+s*.48]).round(7)
a=np.array([.21,.45,.6,.7,.78,.84,.9,.94,.98,1.02,1.06,1.1,1.15,1.2,1.28,1.4,1.6,1.9,2.4,3.35,4.73])
b=np.array([.21,.4,.55,.7,.85,1.,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,1.9,2.,2.15,2.3,2.5,2.75,3.,3.4,3.8,4.2,4.73])
z=np.array([.21,.6,.78,.9,.98,1.025,1.08,1.15,1.22,1.3,1.4,1.46,1.49,1.516,1.54,1.56,1.6,1.7,1.85,2.,2.2,2.5,2.9,3.5,4.1,4.73])
def node(x,y,p,Z):
 m,b0,b1=p
 th=np.r_[b0,np.full(3,b1),np.zeros(7)][:,None]/m
 vals=[];dens=[]
 for u in Z:
  v,w,_=upper(x,[y],u,r,1-m,th,aa=True,z2=1/y)
  vals.append(v);dens.append(w)
 return np.array(vals),np.array(dens)
def fit(i):
 x=a[i];P=[];V=[];D=[]
 for y in b:
  p=rule(x,y)
  v,w=node(x,y,p,z)
  P.append(p);V.append(v);D.append(w)
 path=Path(sys.argv[2]);np.savez(path/f'{i}.npz',p=P,v=V,d=D)
 idx=np.unravel_index(np.argmax(V),np.shape(V))
 with open(path/'progress.log','a') as f:print(i,x,np.max(V),b[idx[0]],z[idx[1]],np.sum(np.array(V)>=-.0003),file=f)
if __name__=='__main__':
 folder=Path(sys.argv[2]);folder.mkdir(exist_ok=True)
 np.savez(folder/'axes.npz',a=a,b=b,z=z)
 with cf.ProcessPoolExecutor(5) as exe:
  list(exe.map(fit,sorted([i for i in range(len(a)) if not (folder/f'{i}.npz').exists()],key=lambda i:abs(a[i]-.98))))

