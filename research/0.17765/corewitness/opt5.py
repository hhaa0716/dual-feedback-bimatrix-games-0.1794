import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def opt(a=1.,b=2.,z=2.,r=.17,g=.22,hh=(214,182,232,31,341),cap=.79,Z=(1.8,1.8,1.8),BL=None,minus=0.00001,lp=0,mode=0,stable=False,mix=2,bb=2.2):
 hh=np.array(hh,dtype=float);hh/=hh.sum();n=len(hh)
 K=2 if BL is None else 3
 D=4 if stable else 4+2*n
 cc=0
 def init(*sh):
    nonlocal cc
    ret=np.arange(cc,cc+np.prod(sh)).reshape(sh)
    cc+=np.prod(sh)
    return ret
 X,Y=init(2,D,K,n)
 alist=np.atleast_1d(a)
 M=init(len(alist),D,n,n)
 S=init(D-1,n,n)
 E=init(1)[0]
 i0=[];j0=[];v0=[];rhs=[]
 def ineq(*terms,limit=0):
    row=len(rhs);rhs.append(limit)
    for j,v in terms:
        i0.append(row);j0.append(j);v0.append(v)
 def H(k,i):return 2+k if stable else 2+2*i+k
 def score(k,i):return Y[H(k,i),k,i]
 for k in range(2):
  for i in range(1,n):ineq((Y[0,k,i],1.),(Y[0,k,i-1],-1.))
  for i in range(n):
   for j in range(i):
    ineq((score(k,i),1),(Y[H(k,i),k,j],-1))
 for e in range(D):
   Ze=z if e==0 else Z[0] if e==1 else Z[1+e%2]
   if e>=D-2:Ze=3.
   ne=1-e if e<2 else (e^1)
   if mode==1 and e>=2:ne=1
   if mode==2 and e==1:ne=2
   for i in range(n):
    for k in range(K):
        if k==2:
            if e>=D-2:
                ineq((Y[e,2,i],-1 if e==D-2 else 1),limit=-1 if e==D-2 else 0)
                ineq((X[e,2,i],1 if e==D-2 else -1),limit=0 if e==D-2 else -1)
            else:ineq((Y[e,2,i],1.),limit=(1-r)-r/bb-minus)
        bk=b if k==0 else BL if k==1 else None
        for bk in (np.atleast_1d(bk) if bk is not None else []):
            ineq((X[e,k,i],1.),(Y[e,k,i],bk),(X[e,k+1,i],-1.),(score(k,i),-bk),limit=-r*(1+bk)-minus)
        if k<2:ineq((Y[e,k,i],1.),(score(k,i),-1))
        if k<2 and e==H(k,i):ineq((X[e,k,i],1.),limit=1-r/(1-r)-minus)
        for zk in np.atleast_1d(Ze):
            ineq((Y[e,k,i],1.),(X[e,k,i],zk),(Y[ne,k,i],-1.),limit=zk*(1-r)-r-minus)
        ineq((Y[e,k,i],1.),(X[e,k,i],1.),limit=2-r/(1-r)-minus)
    for t in range(n):
      u=max(i,t)
      for k in range(min(mix,K)):
        if e>0: ineq((S[e-1,i,t],1.),(Y[0,k,t],-1.),(Y[e,k,u],1.))
        for kx,a in enumerate(alist):ineq((M[kx,e,i,t],1.),(Y[0,k,t],-a),(X[e,k,u],1.),(Y[e,k,u],a))
    for gamma in np.atleast_1d(g):
      if e>0:ineq(*[(S[e-1,i,t],-(1-gamma)*hh[t]) for t in range(n)],limit=gamma*cap-minus)
      for kx,a in enumerate(alist):ineq((E,1.),(X[e,0,i],-1.),*[(M[kx,e,i,t],-(1-gamma)*hh[t]) for t in range(n)],limit=-r*(1+a+gamma)+(e>0)*a*gamma*cap)
 data=coo_matrix((v0,(i0,j0)),shape=(len(rhs),cc)).tocsr()
 obj=np.zeros(cc);obj[E]=-1.
 fit=linprog(obj,data,np.array(rhs),method='highs',bounds=[(0,1)]*M[0,0,0,0]+[(None,None)]*(cc-M[0,0,0,0]))
 if not fit.success:return -1.,None,None
 return -fit.fun,fit.x[X],fit.x[Y]
