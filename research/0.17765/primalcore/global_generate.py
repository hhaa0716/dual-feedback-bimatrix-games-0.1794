from global_verify import tails,twocol,reject,zmin,zmax,Path,json,F
from generate import solve
solve.__globals__['generate']=twocol

def main():
    count=0
    def go(h,bl,bh,zl,zh,lo,d=0):
        nonlocal count
        args=(h,bl,bh,zl,zh,lo)
        v,lam=solve(args)
        if v < -1.3e-6 and reject(args,lam) < -F("1e-6"):
            count+=1
            return lam
        assert d<16,(args,v)
        mid=(zl+zh)/2
        return [go(h,bl,bh,zl,mid,lo,d+1),go(h,bl,bh,mid,zh,lo,d+1)]
    cert=[]
    for bl,bh,al,ah in tails:
        cert.append([go(al,bl,bh,zmin,zmax,1),go(ah,bl,bh,zmin,zmax,0)])
        print('through',bh,'total',count,flush=True)
    Path(__file__).with_name('extra.json').write_text(json.dumps(cert,separators=(',',':')),encoding='utf8')
if __name__=='__main__':main()
