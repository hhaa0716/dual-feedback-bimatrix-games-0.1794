import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix,hstack,eye,kron
from functools import lru_cache
cuts=np.array([0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060])/3060.
def policy(a,b):
    gm=np.clip(.25+.162*(a-1)+.021*(min(b,1.8)-1),.16,.405)
    th=np.interp(b,[.22,.45,.65,.8,.9,1.,1.15,1.4,1.7,2.,2.5,3.5,4.60],[.26,.205,.14,.115,.095,.086,.078,.068,.061,.055,.05,.041,.031])
    return gm,th*np.clip(a+.05,.2,1.3)

def upper(a,bs,z,r=.16999,gamma=None,t=None,cut=cuts,aa=False,lim=False,mid=0,z2=None,b2=None):
    # weighted profile t has 1 col per extra row
    N=len(bs)+1;n=len(cut)-1
    h=np.diff(cut)
    if gamma is None:gamma=policy(a,bs[0])[0]
    if t is None:t=np.r_[policy(a,bs[0])[1],np.zeros(N-2)]
    t=np.asarray(t)
    if t.ndim==1:t=np.where((cut[:-1]<7/12-1e-7)[:,None],t[None,:],0)
    p=np.c_[1.-t.sum(1),t]*(1-gamma)
    phs=p*h[:,None]
    H=np.tril(np.ones((n,n)),-1)@phs
    unit=np.eye(2*n)
    l,u=unit[:n],unit[n:]
    prefix=np.tril(np.ones((n,n)),-1)@(l+u)
    W=np.stack([2*l,l+u,2*u])
    D=np.stack([prefix,prefix+2*l,prefix+l+3*u])
    V=H[None,:,:,None]*W[:,:,None,:]+phs[None,:,:,None]*D[:,:,None,:]
    C=np.zeros((3,n,2,N,2,2,2*n))
    for j in range(2):
        C[:,:,j,:,0,j,:]=-V
        C[:,:,j,0,0,j,:]+=W
        C[:,:,j,:,1,j,:]=-a*V
    C[:,:,0,:,1,:,:]+=a*phs[None,:,:,None,None]
    if mid:
        p1=np.array([0.5-.5/np.sqrt(3),0.5+.5/np.sqrt(3)]) if mid==1 else np.array([0.5])
        C=np.einsum("uk,kniabcd->uniabcd",np.stack([(1-p1)**2,2*p1*(1-p1),p1**2],axis=1),C)
    I=np.eye(4*N)
    X,Y=I.reshape(2,N,2,4*N).transpose(2,0,1,3)
    M=[*I];J=[1.]*(4*N)
    for j in range(2):
        for k,b in enumerate(bs):
            M.append(X[j,k]-X[j,k+1]+b*Y[j,k]);J.append(b*(1-r)-r)
        if lim:
            M.append(bs[-1]*Y[j,N-1]);J.append(bs[-1]*(1-r)-r)
        M.append(X[j,N-1]+Y[j,N-1]);J.append(2-r/(1-r))
    for k in range(N):
        M.append(Y[0,k]+z*X[0,k]-Y[1,k]);J.append(z*(1-r)-r)
    if z2 is not None:
        lo,hi=z2 if isinstance(z2,tuple) else (z2,z2)
        for k in range(N):M.append(Y[1,k]+(r*lo+(1-r)*hi)*X[1,k]);J.append((1-r)*(1+hi))
    if b2 is not None:
        for j in range(2):M.append(X[j,1]+b2*Y[j,1]);J.append((1-r)*(1+b2))
    M=np.vstack(M);J=np.array(J)
    S=C.shape[0]
    cost=np.r_[np.zeros(2*n),np.full(2*n,a*gamma*min(.825,z*(1-2*r)-r)),np.tile(J/S,S*n)]
    Q=hstack([csr_matrix(C.reshape(-1,4*n)),kron(eye(S*n),csr_matrix(-M.T))])
    eq=np.r_[np.ones(4*n),np.zeros(S*n*len(J))][None,:]
    res=linprog(cost,Q,np.zeros(Q.shape[0]),eq,[1],method='highs',options={'threads':1})
    if not res.success:raise RuntimeError(res.message)
    val=res.fun-r*(1+gamma+a)
    if aa:return val,res.x[:4*n],-res.ineqlin.marginals.reshape(S,n,2,N,2)*S
    return val
if __name__=='__main__':
 import time
 start=time.time()
 for r in [.1794,.179,.177,.175,.17,.16999]:
  for a,b,z in [(1,1,1),(1.065,1.52,1.21),(.95,.85,1.2),(1.,1.3,1.2),(1.,1.5,1.5)]:
   d2=upper(a,[b],z,r)
   d3=upper(a,[b,b],z,r)
   d4=upper(a,[b,b,b],z,r)
   dlim=upper(a,[b,b],z,r,lim=True)
   print(r,a,b,z,*np.round([d2,d3,d4,dlim],7),flush=True)
 print('time',time.time()-start)



