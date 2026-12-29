"""Check the submitted inequalities. Requires Python 3.9+ and GCC with __int128."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def run(argv,folder):
    print(" ".join(str(x) for x in argv),flush=True)
    subprocess.run(argv,cwd=folder,check=True)

def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    src=Path(__file__).resolve().parent
    run([sys.executable,'-B','check_dynamic.py'],src)
    run([sys.executable,'-B','audit_tight.py'],src)
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        exe=tmp/('verify.exe' if os.name=='nt' else 'verify')
        flags=['-std=c++17','-O3','-ftrapv']
        if '--serial' not in sys.argv:
            flags.append('-fopenmp')
        run(['g++',*flags,src/'verify.cpp','-o',exe],tmp)
        for file in ('audit_tight.py','mesh.txt'):
            shutil.copyfile(src/file,tmp/file)
        run([exe],tmp)
        run([sys.executable,'-B','audit_tight.py'],tmp)
    print('Finite certificate checks passed.')

if __name__=='__main__':
    main()
