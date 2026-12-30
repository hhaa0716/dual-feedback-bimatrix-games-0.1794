from verify import *
def twocol(ah,bl,bh,zl,zh,lo=0,n=12):
    ah,bl,bh,zl,zh=map(F,[ah,bl,bh,zl,zh])
    b=r*bl+R*bh
    z=r*zl+R*zh
    A=[]
    def lt(q,c,s='E'):A.append((dict(q),c,s))
    # high a: Z=X/a, V=1/a, W=Y. low slopes: Z=X, V=a, W=aY.
    tau=F('1e-7')
    s=12*n
    tot=row()
    h=ah if lo else 1/ah
    lt({s:1},h)
    lt({s:-1},-r/R)
    for k in range(0,s,4):
        for j in (k,k+2):
            lt({j+lo:1,s:-1},0)
            lt({j:1 if not lo else h,j+1:h if not lo else 1},h*(2-r/R)+tau)
            if lo:lt({j:h,j+1:b},h*R*(1+bh)+tau)
            else:lt({j:1,j+1:h*b},h*R*(1+bh)+tau)
        tot[k+1]=F(1,3*n)
        if lo:lt({k:h*z,k+1:1,k+3:-1,s:-R*zh+r+z},h*z+tau)
        else:lt({k:z,k+1:h,k+3:-h},h*(R*zh-r)+tau)
    for i in range(n):
        for right in [0,1]:
            for e in (0,1):
                q=row();p=row()
                plus(q,tot,-1);q[s]+=r;plus(p,tot,-1)
                for j in range(i,n):
                    for o in range(3):
                        u=F(0) if i<j else F(o if right else 2-o,3)
                        v=F(1,3*n) if i<j else (i*u+F(([0,0,3] if right else [0,2,1])[o],3))/n
                        idx=12*j+4*o+2*e
                        q[idx]+=v-u
                        q[idx+1]+=v
                        p[idx+1]+=v
                lt(q,tau-r,'H')
                lt(p,tau,'score')
    return s+1,A


import verify
import legacy

def reject(args,lam):
    n,A=twocol(*args)
    V=row();c=F(0)
    assert lam and all(0<=j<len(A) for j in lam)
    for i,h in lam.items():
        assert h>0 and type(h)==int
        e,f,s=A[i]
        plus(V,e,h)
        c+=h*f
    return (c+sum(max(0,-x) for x in V.values()))/10**10

tails=[tuple(map(F,line.split())) for line in '''
.204 .5 .305 2.91
.5 1 .318 2.86
1 1.8 .33 2.83
1.8 2.5 .34 2.78
2.5 4.89 .33 2.81
'''.strip().splitlines()]
zmin=F('.204')
zmax=F('4.89')
q=r/R
L=R/r

def profile():
    a={q,L,lower,upper}
    b={q,L}
    for bl,bh,al,ah in tails:
        a.update([al,ah]);b.update([max(q,bl),min(L,bh)])
    a.update(F(ah) for ah,wl in legacy.GOALS)
    for bl,bh,_ in bands:b.update([max(q,bl),min(L,bh)])
    a,b=sorted(a),sorted(b)
    assert min(a)==min(b)==q and max(a)==max(b)==L
    def in_box(a,b):
        for bl,bh,al,ah in tails:
            if bl<=b<=bh and (a<=al or ah<=a):return q
        c=[L]+[max(q,F(wl)) for ah,wl in legacy.GOALS if a<=F(ah)]
        if lower<=a<=upper:
            c.extend(max(q,w) for l,h,w in bands if l<=b<=h)
        return min(c)
    def volume(amin,amax):
        ans=F(0)
        assert amin in a and amax in a
        for a1,a2 in zip(a,a[1:]):
            if a1<amin or a2>amax:continue
            for b1,b2 in zip(b,b[1:]):
                w=in_box((a1+a2)/2,(b1+b2)/2)
                ans+=(a2-a1)*(b2-b1)*(L-w)
        return ans/((amax-amin)*(L-q)**2)
    for x,y in ((q,L),(lower,upper)):
        v=volume(x,y)
        print('Union in (a,b,w), a in',x,y,':',v,float(v))
        assert v<1

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    verify.main()
    legacy.main()
    assert verify.r==legacy.r==r and zmin<q<L<zmax
    cert=json.loads(Path(__file__).with_name('extra.json').read_text(encoding='utf8'))
    assert len(cert)==len(tails)
    boxes=0
    score=-1
    def visit(c,h,bl,bh,zl,zh,lo):
        nonlocal boxes,score
        if isinstance(c,list):
            l,r=c
            z=(zl+zh)/2
            visit(l,h,bl,bh,zl,z,lo)
            visit(r,h,bl,bh,z,zh,lo)
            return
        m={int(i):v for i,v in c.items()}
        v=reject((h,bl,bh,zl,zh,lo),m)
        assert v < -F("1e-6"),(v,h,bl,bh,zl,zh,lo)
        boxes+=1;score=max(score,v)
    edge=zmin
    for (bl,bh,al,ah),(cl,ch) in zip(tails,cert):
        assert edge==bl<bh and q<al<1<ah<L
        visit(cl,al,bl,bh,zmin,zmax,1)
        visit(ch,ah,bl,bh,zmin,zmax,0)
        edge=bh
    assert edge==zmax
    print('PASS tails',boxes,'max upper',score,float(score))
    profile()

if __name__=='__main__':main()
