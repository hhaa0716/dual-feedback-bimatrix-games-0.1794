"""Replay certificates in a temporary directory. Python 3.10+, g++ with __int128."""
import shutil, sys, subprocess, os, hashlib, tempfile, argparse
from pathlib import Path
if not __debug__:raise RuntimeError("Assertions required")
root=Path(__file__).resolve().parent
def run(cwd,*args):
    print('+',cwd.name,*[str(x) for x in args],flush=True)
    subprocess.run(args,cwd=cwd,check=True)
def py(cwd,*args):
    run(cwd,sys.executable,'-X','utf8','-B',*args)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--quick',action='store_true')
    p.add_argument('--serial',action='store_true')
    p.add_argument('--general-only',action='store_true')
    p.add_argument('--partial-only',action='store_true')
    a=p.parse_args()
    if a.general_only and a.partial_only:p.error('incompatible flags')
    if (root/'SHA256SUMS').exists():
        for line in (root/'SHA256SUMS').read_text().splitlines():
            digest,path=line.split('  ',1)
            assert hashlib.sha256((root/path).read_bytes()).hexdigest()==digest,path
        print('SHA-256 OK',flush=True)
    with tempfile.TemporaryDirectory() as t:
        d=Path(t)
        for sub,prog in [('general','multi'),('frontier','scan')]:
            if sub=='frontier' and a.general_only or sub=='general' and a.partial_only:continue
            cwd=d/sub
            cwd.mkdir()
            for name in ['mesh.txt','extra.txt','simplex.h',prog+'.cpp','check.py' if sub=='general' else 'volume.py']:
                shutil.copyfile(root/sub/name,cwd/name)
            if sub=='general':
                py(root,'dynamic.py')
                py(cwd,'check.py')
            else:
                py(root,'dynamic.py','frontier')
                for folder,script in [('primalcore','verify'),('primalcore','global_verify'),
                     ('corejoint','verify'),('corejoint','focus'),('corewitness','verify'),
                     ('corewitness','mixed_cap'),('coreoff','cut')]:
                    py(root/folder,script+'.py')
                py(root/'coreoff','verify.py',root/'frontier/mesh.txt')
            if a.quick:continue
            exe=cwd/(prog+('.exe' if os.name=='nt' else ''))
            flags=['-std=c++17','-O3','-ftrapv']
            if not a.serial:flags.append('-fopenmp')
            run(cwd,'g++',*flags,prog+'.cpp','-o',exe)
            run(cwd,exe)
            if sub=='frontier':
                py(cwd,'volume.py')
                assert (cwd/'coverage.csv').read_bytes()==(root/sub/'coverage.csv').read_bytes()
                print('0.16999 partial coverage report verified.')
            else:print('Full 0.17765 static certificate accepted.')
        if a.quick:print('Quick checks passed. Full box enumeration skipped.')
if __name__=='__main__':main()