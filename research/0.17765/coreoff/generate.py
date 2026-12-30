import warnings,json,numpy as np
from scipy.optimize import linprog
warnings.filterwarnings('ignore')
from math import comb
def solve(A=(1,1),B=(1.5,1.5),D=(4.,4.89),G=(.3,.33),r=.16999,n=6,ret=False):
 m=1-max(G);R=1-r;nc=4*n
 E=np.eye(nc);A0=E[:n]*n*2;A1=E[n:2*n]*n*2;lam=E[2*n:].sum(0)
 cnt=np.cumsum(A0+A1,axis=0)/(2*n)-(A0+A1)/(2*n)
 xxx=np.arange(5)/4
 I=xxx.reshape(1,-1,1)
 T=(np.arange(n)[:,None,None]+I)/n
 f=(1-I)*A0[:,None,:]+I*A1[:,None,:]
 H=cnt[:,None,:]+I*(A0[:,None,:]+f)/(2*n)
 s=f*T+H
 d1=(1-m*T)**2
 inv=np.linalg.inv(np.array([[comb(4,o)*x**o*(1-x)**(4-o) for o in range(5)] for x in xxx]))
 def B4(A):return np.einsum('ix,kxj->kij',inv,A)
 F=np.roll(H,2*n,axis=2);fp=np.roll(f,2*n,axis=2)
 x0=B4(f*d1);xm=B4(s*d1);y0=B4((np.ones(nc)-s)*d1)
 x1=B4(m*(F+T*fp*(1-m*T)));y1=B4(fp*d1)
 factors=np.array([np.array([(5-j)/(1-m*i/n)**2+(j+1)/(1-m*(i+1)/n)**2 for j in range(5)]) for i in range(n)])/(30*n)
 vec=[];obj=[]
 from itertools import product
 for a,b,g,theta in product(set(A),set(B),set(G),[1/u for u in set(D)]):
    x=x0-(1-g)*xm-theta*g*(a*x1+b*y1)
    y=a*y0*(1-g)-g*(a*x1+b*y1)
    vs=np.stack([x,y,x+(R-r/B[1])*y,y+(R-r*B[0])*x])
    vec.append(vs.reshape(4*n*5,nc))
    z=(1+a)*r+g*r*(1+b)-g*R-b*g +r*(a+b*g)+theta*(a*g*r-R*(a+b*g))
    obj.append(-(r*(1+a+g))*(np.ones(nc)-lam)-z*lam)
 from scipy.sparse import csr_matrix,eye,vstack,hstack,kron
 k=len(vec);Q=5*n
 Y=np.zeros((k,nc+Q*k+1))
 for i,val in enumerate(obj):
    Y[i,:nc]=val; Y[i,nc+i*Q:nc+(i+1)*Q]=factors.flatten()
    Y[i,-1]=-1
 M=hstack([csr_matrix(np.vstack(vec)),-kron(eye(k),vstack([eye(Q)]*4)),np.zeros((4*k*Q,1))])
 mat=vstack([M,csr_matrix(Y)]).tocsr()
 eq=np.zeros(mat.shape[1]);eq[:2*n]=1
 cost=np.zeros_like(eq);cost[-1]=1
 f=linprog(cost,mat,np.zeros(mat.shape[0]),eq[None,:],[1.],bounds=[(0,None)]*(len(eq)-1)+[(None,None)],method='highs',options={'threads':1})
 if not f.success:return 1.
 return (f.fun,f.x[:nc]) if ret else f.fun

SCALE=10**9
steps=[(204,440,44),(400,440,40),(600,400,36),(1000,340,33),(1400,313,31),(1600,300,30),(2200,266,31),(2600,255,32),(3200,245,34),(3800,234,36),(4300,222,37),(4890,210,37)]
def gen(p0,p1,k=0):
 b0,g0,d0=p0
 b1,g1,_=p1
 q=solve(A=(.98,1.02),B=(b0/1000,b1/1000),D=(d0/10,float('inf')),G=(g0/1000,g1/1000),n=6,ret=True)
 if isinstance(q,tuple) and q[0]<-1e-4:
    t=np.round(np.maximum(q[1],0)*SCALE).astype(int)
    t[t[:12].argmax()]+=SCALE-t[:12].sum()
    return [[b0,b1,round(g0*10000),round(g1*10000),d0,t.tolist()]]
 if k>6:
    print('relax',b0,b1,g0,g1,d0,flush=True)
    assert d0<44
    return gen((b0,g0,d0+1),p1,k)
 b=(b0+b1)//2
 g=round(g0+(g1-g0)*(b-b0)/(b1-b0),4)
 return gen(p0,(b,g,d0),k+1)+gen((b,g,d0),p1,k+1)
if __name__=='__main__':
 rows=[]
 for i,p0 in enumerate(steps[:-1]):
   s=gen(p0,steps[i+1]);rows+=s
   print('rows',p0,len(s),flush=True)
   with open('cut.json','w') as f:f.write('[\n'+',\n'.join(json.dumps(v) for v in rows)+'\n]\n')
