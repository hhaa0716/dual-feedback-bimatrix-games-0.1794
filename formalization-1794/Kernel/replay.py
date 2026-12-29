"""Compile the geometry and resumable arithmetic shards using the kernel."""
from concurrent.futures import ThreadPoolExecutor
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from assemble import COUNT, ROOT, ROWS, COLS, Grid

EXT = ".exe" if os.name == "nt" else ""
CORE = ["Stitch/CoverList","Numeric/Core","Numeric/Formula","Numeric/Check",
        "Numeric/Decode","Numeric/Sound","Kernel/Grid"]

def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""):
            h.update(b)
    return h.hexdigest()

def call(args,cwd,env):
    p = subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
    if p.returncode or "sorryAx" in p.stdout or "declaration uses 'sorry'" in p.stdout:
        raise RuntimeError(str(args[0])+" failed\n"+p.stdout)
    return p.stdout

class Build:
    def __init__(self,args):
        self.args = args
        self.out = args.out.resolve()
        for part in ("Forest","Numeric","Stitch","Kernel"):
            (self.out/part).mkdir(parents=True,exist_ok=True)
        self.env = os.environ.copy()
        self.env["LEAN_NUM_THREADS"]="1"
        self.env["LEAN_PATH"]=str(self.out)
        lean = args.bin.resolve()/("lean"+EXT) if args.bin else "lean"
        pre = Path(call([lean,"--print-prefix"],ROOT,self.env).strip())
        self.lean=pre/"bin"/("lean"+EXT)
        self.checker=pre/"bin"/("leanchecker"+EXT)
        self.env["PATH"]=str(pre/"bin")+os.pathsep+self.env["PATH"]
        v = call([self.lean,"--version"],ROOT,self.env).strip()
        if "version 4.33.1" not in v:
            raise ValueError("Lean release 4.33.1 required")
        print(v,flush=True)
        self.version=v
        self.pool=ThreadPoolExecutor(max_workers=args.jobs)
        self.source={}
        self.replay=args.replay

    def module(self,name,src,deps=(),show=False):
        """Only reuse artifacts bound to the complete upstream and source digest."""
        src=src.encode() if isinstance(src,str) else src
        code=self.out/(name+".lean")
        obj=code.with_suffix(".olean")
        state=code.with_suffix(".json")
        d=sha256(src).hexdigest()
        sig=sha256((self.version+d+"".join(self.source[k] for k in deps)).encode()).hexdigest()
        self.source[name]=sig
        if state.is_file() and obj.is_file() and code.is_file():
            meta=json.loads(state.read_text(encoding="utf8"))
            if (meta["input"]==sig and digest(code)==d and digest(obj)==meta["output"]):
                if self.replay and not meta["replay"]:
                    m=name.replace("/",".")
                    r=call([self.checker,"-v",m],self.out,self.env)
                    if "replaying "+m not in r:
                        raise RuntimeError("Missing replay of "+m)
                    meta.update(replay=True,log=meta["log"]+r)
                    tmp=state.with_suffix(".tmp")
                    tmp.write_bytes(json.dumps(meta,ensure_ascii=False).encode())
                    tmp.replace(state)
                    print("Replayed",name,d,flush=True)
                if show:
                    print("Reused",name,d,flush=True)
                return
        code.write_bytes(src)
        t=time.monotonic()
        s=call([self.lean,"-j1","-DwarningAsError=true","-o",obj,name+".lean"],
               self.out,self.env)
        if self.replay:
            m=name.replace("/",".")
            r=call([self.checker,"-v",m],self.out,self.env)
            if "replaying "+m not in r:
                raise RuntimeError("Missing replay of "+m)
            s+=r
        meta=dict(input=sig,output=digest(obj),source=d,replay=self.replay,log=s)
        tmp=state.with_suffix(".tmp")
        tmp.write_bytes(json.dumps(meta,ensure_ascii=False).encode())
        tmp.replace(state)
        print(f"Checked {name} {d} {time.monotonic()-t:.2f}s",
              s.strip() if show else "",flush=True)

    def core(self):
        for i,name in enumerate(CORE):
            self.module(name,(ROOT/(name+".lean")).read_bytes(),CORE[:i],show=True)

    def layout(self,grid,rows):
        def work(a):
            self.module(f"Forest/L{a:02d}",grid.layout(a),["Kernel/Grid"],show=True)
        list(self.pool.map(work,rows))
        if len(rows)==ROWS:
            self.module("Forest/Link",grid.link(),[f"Forest/L{i:02d}" for i in range(ROWS)],show=True)
            print("Layout checked for all 952 cells and 78188 boxes. Numerical evaluations are separate.",flush=True)


    def inputs(self):
        """Construct ordinary witness files on first use. Neither program
        computing these files supplies a Lean theorem."""
        a = self.args
        if a.leaves is None:
            a.leaves = self.out/"leaves.txt"
            if not a.leaves.is_file():
                target = a.leaves.with_suffix(".partial")
                print(call([self.lean,"-j1","--run","Numeric/Main.lean","--leaves",target],
                           ROOT,self.env),flush=True)
                target.replace(a.leaves)
        if a.mode!="layout" and a.witness is None:
            a.witness = self.out/"witnesses.bin"
            if not a.witness.is_file():
                exe=self.out/("propose"+EXT)
                flags=[] if a.serial else ["-fopenmp"]
                call(["g++","-std=c++17","-ftrapv","-O3",*flags,"Numeric/export.cpp",
                      "-o",exe],ROOT,self.env)
                target=a.witness.with_suffix(".partial")
                env={**self.env,"OMP_NUM_THREADS":str(a.jobs)}
                print(call([exe,"certificate/mesh.txt",a.leaves.resolve(),target],ROOT,env),flush=True)
                target.replace(a.witness)
        if a.witness and a.mode!="layout":
            print("Witness bytes",a.witness.stat().st_size,"SHA256",digest(a.witness),flush=True)


    def link(self):
        deps = [p.resolve() for p in self.args.packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
        if not any((p/"Mathlib").is_dir() for p in deps):
            raise RuntimeError("Pass --packages with the pinned Mathlib cache")
        self.env["LEAN_PATH"]=os.pathsep.join(map(str,[self.out]+deps))
        lib=self.args.build.resolve()
        if not (lib/"Stitch/RationalGame.olean").is_file():
            raise RuntimeError("Pass --build with the ordinary compiled Stitch modules")
        for part in ["Stitch","Numeric"]:
            for p in (lib/part).glob("*.olean"):
                if part+"/"+p.stem not in CORE:
                    dest=self.out/part/p.name
                    if not dest.is_file() or digest(dest)!=digest(p):
                        shutil.copyfile(p,dest)
        self.source["Core"]=sha256(b"".join((ROOT/p).read_bytes() for p in
            sorted(f.relative_to(ROOT) for f in (ROOT/"Stitch").glob("*.lean")))).hexdigest()
        self.module("Kernel/Accepted",(ROOT/"Kernel/Accepted.lean").read_bytes(),["Numeric/Sound"])

    def packed(self,*entries,light=False):
        import re
        (self.out/"Packed").mkdir(exist_ok=True)
        def visit(name):
            if name in self.source:
                return
            code=(ROOT/(name+".lean")).read_text(encoding="utf-8-sig")
            ds=["Numeric/Sound"] if light else ["Core","Kernel/Accepted"]
            for target in re.findall(r"^import (Packed\.\w+)",code,re.M):
                other=target.replace(".","/")
                visit(other)
                ds.append(other)
            self.module(name,code,ds,show=True)
        for entry in entries or ("Packed/Check",):
            visit(entry)

    def arithmetic(self,grid,frames,parts):
        packed=self.args.mode=="packed"
        fast=self.args.mode=="fast"
        predicate="Stitch.Packed.Fast.Checked" if fast else "Accepted" if packed else "Checked"
        started=time.monotonic()
        def work(part):
            deps=[f"Forest/L{part.a:02d}"]
            if packed:
                deps.append("Packed/Check")
            if fast:
                deps.extend(["Packed/FastLiteral","Packed/FastTest"])
            group=fast and self.args.group_from is not None and part.lo+1>=self.args.group_from
            table=fast and self.args.table_from is not None and part.lo+1>=self.args.table_from
            if group or table:
                deps.append("Packed/FastGroup")
            if table:
                deps.append("Packed/FastTable")
            src=grid.arithmetic(part,frames,packed,fast,group or table,table)
            self.module("Forest/"+part.tag,src,deps)
            return part.hi-part.lo
        done=0
        for n in self.pool.map(work,parts):
            done+=n
            print(f"Shard subtotal {done} / {COUNT} leaves ({time.monotonic()-started:.1f}s)",flush=True)
        # Every job has committed an independent source, object and dependency digest.
        # Whole cells, rows and eventually the full forest are joined without
        # adding any axiom or relying on a numerical digest as proof.
        def cell(ab):
            a,b=ab
            ds=["Forest/"+p.tag for p in grid.cells[a][b]]
            if all(k in self.source for k in ds):
                self.module(f"Forest/C{a:02d}_{b:02d}",grid.close_cell(a,b,predicate),ds,show=True)
        # A complete row may close its 34 cells directly. A partial row
        # still records proofs of each complete cell in the selection.
        rows={a:[f"Forest/{p.tag}" for ps in grid.cells[a] for p in ps] for a in range(ROWS)}
        joined={a for a,ds in rows.items()
                if self.args.join_rows and all(k in self.source for k in ds)}
        jobs=[(a,b) for a in range(ROWS) if a not in joined for b in range(COLS)]
        list(self.pool.map(cell,jobs))
        def row(a):
            if a in joined:
                self.module(f"Forest/R{a:02d}",grid.joined_row(a,predicate),rows[a],show=True)
                return
            ds=[f"Forest/C{a:02d}_{b:02d}" for b in range(COLS)]
            if all(k in self.source for k in ds):
                self.module(f"Forest/R{a:02d}",grid.close_row(a,predicate),ds,show=True)
        list(self.pool.map(row,range(ROWS)))
        if done!=COUNT:
            print(f"PARTIAL: {done} leaves in selected shards. No whole-forest conclusion.",flush=True)
            return
        ds=["Forest/Link"]+[f"Forest/R{a:02d}" for a in range(ROWS)]
        self.module("Forest/All",grid.close_all(predicate),ds,show=True)
        print(f"PASS: all {COUNT} numerical witnesses assembled by kernel reduction.",flush=True)
        if not self.args.game:
            return
        if fast:
            self.link()
            self.packed("Packed/FastCheck")
        self.module("Kernel/Game",(ROOT/"Kernel/Game.lean").read_bytes(),["Core","Kernel/Accepted"])
        src=(ROOT/"Kernel/Final.lean.in").read_text(encoding="utf8")
        name="static_of_accepted" if packed else "static_of_leaves"
        deps=["Kernel/Game","Forest/All"]
        if fast:
            deps.append("Packed/FastCheck")
            src="import Packed.FastCheck\n"+src.replace("__STATIC__ allLeaves",
              "static_of_accepted (fun b hb => Stitch.Packed.Fast.sound (allLeaves b hb))")
        self.module("Forest/Final",src.replace("__STATIC__",name),deps,show=True)
        print("PASS: numerical forest linked to game theorems.",flush=True)

def main():
    sys.stdout.reconfigure(encoding="utf8")
    sys.stderr.reconfigure(encoding="utf8")
    sys.path.insert(0,str(ROOT))
    from assemble import Frames
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--bin",type=Path)
    p.add_argument("--leaves",type=Path)
    p.add_argument("--serial",action="store_true",help="disable OpenMP for proposal generation")
    p.add_argument("--witness",type=Path)
    p.add_argument("--build",type=Path,default=ROOT/".lake/build/lib/lean")
    p.add_argument("--packages",type=Path,default=ROOT/".lake/packages")
    p.add_argument("--mode",choices=["layout","scalar","packed","fast"],default="layout")
    p.add_argument("--size",type=int,default=16)
    p.add_argument("--group-from",type=int,help="use grouped fast proofs for shards whose first row is at or above this one-based index")
    p.add_argument("--table-from",type=int,help="use shared slope tables from this one-based shard start (default 1 in fast mode unless --group-from is given)")
    p.add_argument("--rows",nargs="+",help="one-based inclusive ranges, expanded to complete shards")
    p.add_argument("-j","--jobs",type=int,default=1)
    p.add_argument("--join-rows",action="store_true",help="assemble complete rows directly from their arithmetic shards")
    p.add_argument("--replay",action="store_true")
    p.add_argument("--game",action="store_true",help="link full forest into the rational game theorem")
    args=p.parse_args()
    if args.group_from is not None and (args.mode!="fast" or not 1<=args.group_from<=COUNT):
        p.error("--group-from requires --mode fast and a one-based leaf number")
    if args.table_from is not None and (args.mode!="fast" or not 1<=args.table_from<=COUNT):
        p.error("--table-from requires --mode fast and a one-based leaf number")
    if args.mode=="fast" and args.group_from is None and args.table_from is None:
        args.table_from=1
    if not 1<=args.size<=256 or args.jobs<1:
        p.error("Use 1..256 leaves per shard and at least one worker")
    b=Build(args)
    b.core()
    b.inputs()
    grid=Grid(args.leaves,args.size)
    parts=grid.blocks
    if args.rows:
        chosen=set()
        for s in args.rows:
            l,*r=s.split("-")
            first=int(l)
            last=int(r[0]) if r else first
            if len(r)>1 or not 1<=first<=last<=COUNT:
                p.error("Rows must be one-based inclusive ranges")
            chosen.update(range(first-1,last))
        parts=[b for b in parts if any(i in chosen for i in range(b.lo,b.hi))]
    try:
        b.layout(grid,sorted({part.a for part in parts}))
        if args.mode!="layout":
            if args.mode=="fast":
                b.packed("Packed/FastLiteral","Packed/FastTest",light=True)
                if args.group_from is not None and any(i.lo+1>=args.group_from for i in parts):
                    b.packed("Packed/FastGroup",light=True)
                if args.table_from is not None and any(i.lo+1>=args.table_from for i in parts):
                    b.packed("Packed/FastTable",light=True)
            elif args.mode=="packed" or args.game:
                b.link()
            if args.mode=="packed":
                b.packed()
            b.arithmetic(grid,Frames(args.witness),parts)
    finally:
        b.pool.shutdown(cancel_futures=True)

if __name__=="__main__":
    main()
