import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import warnings
warnings.simplefilter('ignore')
def opt(a=1.,b=1.8,z=1.5,r=.16999,g=.22,hh=(214,182,232,31,341),cap=.79,Z=(.8,1.),c=1.,reserve=.00001,mode=0,add=False,meane=False,chain=False,conv=True,cfix=False,crossu=True,vmax=False,theta=(0,1),pe=None):
    h=np.array(hh,dtype=float);h/=h.sum();n=len(h)
    K=3 if add else 2
    if pe is None:pe=[theta]*n
    D=3
    cc=0
    def init(*sh):
        nonlocal cc
        ret=np.arange(cc,cc+np.prod(sh)).reshape(sh)
        cc+=np.prod(sh)
        return ret
    X,Y=init(2,D,K,n)
    M=init(D,n,n)
    S=init(D-1,n,n)
    E=init(1)[0]
    i0=[];j0=[];v0=[];rhs=[]
    def put(*terms,limit=0):
        row=len(rhs);rhs.append(limit)
        for j,v in terms:
            i0.append(row);j0.append(j);v0.append(v)
    R=1-r;q=r/R
    colZ=[z,*Z]; col_next=([1,0,0],[1,2,1],[1,2,0],[1,0,1])[mode]
    for k in range(K):
        for i in range(1,n) if k<2 else []:
            put((Y[0,k,i],1.),(Y[0,k,i-1],-1.))
            put((Y[2,k,i],1.),(Y[2,k,i-1],-1.))
    for e in range(D):
        Ze=colZ[e]
        ne=col_next[e]
        if cap*(int(e==0)-int(ne==0))+r*Ze >R*Ze-r-reserve:return -1.,None,None
        for i in range(n):
            for k in range(K):
                put((X[e,k,i],1.),(Y[e,k,i],1.),limit=2-q-reserve)
                if (e==2 and k<2) or vmax:put((X[e,k,i],1.),limit=1-q-reserve if e==2 else 1-reserve)
                if k<2:
                    put((Y[e,k,i],1.),(Y[2,k,i],-1.))
                    put((Y[2,k,i],-1.),limit=-.001)
                if k==2:put((X[e,k,i],1.),(Y[e,k,i],2.6),limit=2.6*R-r-reserve+(.79 if e else 0))
                if Ze:
                    put((Y[e,k,i],1.),(X[e,k,i],Ze),(Y[ne,k,i],-1.),limit=Ze*R-r-reserve)
                if k==0:
                    terms=[(X[e,k,i],1.),(Y[e,k,i],b),(X[e,k+1,i],-1.)]
                    if chain:put(*terms,(Y[2,k,i],-b),limit=-r*(1+b)-reserve)
                    else:put(*terms,limit=R*b-r-reserve)
                if (k<2 and conv) or k==1:
                    terms=[(X[e,k,i],1.),(Y[e,k,i],c),(Y[2,k,i],-c)]
                    if add:put(*terms,(X[e,2,i],-1.),limit=-r*(1+c)-reserve)
                    else:put(*terms,limit=R-r*c-reserve)
                if meane and k<2:
                    put((Y[e,k,i],1.),(X[e,k,i],Ze),(Y[2,k,i],-1.),limit=Ze*R-r-reserve)
            for t in range(n):
                u=max(i,t)
                for theta in pe[t]:
                    if e>0:put((S[e-1,i,t],1.), *[(Y[0,k,t],-wt) for k,wt in enumerate([1-theta,theta])], *[(Y[e,k,u],wt) for k,wt in enumerate([1-theta,theta])])
                    put((M[e,i,t],1.), *[(Y[0,k,t],-a*wt) for k,wt in enumerate([1-theta,theta])], *[(X[e,k,u],wt) for k,wt in enumerate([1-theta,theta])], *[(Y[e,k,u],a*wt) for k,wt in enumerate([1-theta,theta])])
            for gamma in np.atleast_1d(g):
                if e>0:put(*[(S[e-1,i,t],-(1-gamma)*h[t]) for t in range(n)],limit=gamma*(cap-.001))
                put((E,1.),(X[e,0,i],-1.),*[(M[e,i,t],-(1-gamma)*h[t]) for t in range(n)],limit=-r*(1+a+gamma)+(e>0)*a*gamma*cap)
    Z0=init(n)
    for gamma in np.atleast_1d(g):
        for t in range(n):
            for theta in pe[t]:
                put((Z0[t],1.),(Y[0,0,t],theta-1),(Y[0,1,t],-theta))
        put((E,1.),*[(Z0[t],-(1-gamma)*a*h[t]) for t in range(n)],limit=a*gamma*cap-r*(1+a+gamma)-2/4096)
    B=coo_matrix((v0,(i0,j0)),shape=(len(rhs),cc)).tocsr()
    obj=np.zeros(cc);obj[E]=-1.
    fit=linprog(obj,B,np.array(rhs),method='highs',bounds=[(0,1)]*M[0,0,0]+[(None,None)]*(cc-M[0,0,0]),options={'threads':1})
    if not fit.success:return -1.,None,None
    return -fit.fun,fit.x[X],fit.x[Y]
