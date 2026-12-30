"""Build all maintained Lean sources. Use a fresh output directory for independent checks."""
import argparse, hashlib, os, re, shutil, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "Kernel"))
from replay import Build, call, digest

PARTS = ("Stitch","Numeric","Feedback","OracleCost","Bit","Kernel","Packed","Fixed","Uniform","Tape")

def sources():
    data = {}
    for part in PARTS:
        for f in sorted((ROOT/part).glob("*.lean")):
            data[part+"/"+f.stem]=f.read_bytes()
    data["Stitch"]=(ROOT/"Stitch.lean").read_bytes()
    return data

def build(args):
    b=Build(args)
    deps=[p.resolve() for p in args.packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
    if not any((p/"Mathlib").is_dir() for p in deps):
        raise RuntimeError("Missing Mathlib cache")
    b.env["LEAN_PATH"]=os.pathsep.join(str(d) for d in [b.out]+deps)
    for part in PARTS:
        (b.out/part).mkdir(exist_ok=True)
    if args.link_only:
        if not args.forest:
            raise ValueError("--link-only needs --forest")
        return link(args.forest.resolve(),b,deps)
    data=sources()
    edges={}
    for k,v in data.items():
        text=v.decode("utf-8-sig")
        targets=re.findall(r"^(?:public )?import ([\w.]+)",text,re.M)
        edges[k]={n.replace(".","/") for n in targets if n.split(".")[0] in PARTS}
        if re.search(r"\b(?:sorry|admit|native_decide|axiom|implemented_by|extern)\b",
                     re.sub(r"/-.*?-/|--[^\n]*","",text,flags=re.S)):
            raise ValueError("Review source in "+k)
    names=set()
    def add(k):
        if k in names:
            return
        names.add(k)
        for t in edges[k]:
            add(t)
    for k in args.only or data:
        add(k.replace(".","/"))
    def one(k):
        if args.base and "/" in k and k.split("/")[0] in PARTS[:4]:
            obj=args.base/(k+".olean")
            dst=b.out/(k+".olean")
            if not dst.is_file() or digest(dst)!=digest(obj):
                shutil.copyfile(obj,dst)
            (b.out/(k+".lean")).write_bytes(data[k])
            b.source[k]=hashlib.sha256(data[k]+digest(dst).encode()).hexdigest()
            print("Prebuilt",k,hashlib.sha256(data[k]).hexdigest(),flush=True)
        else:
            b.module(k,data[k],sorted(edges[k]),show=True)
    todo=[k for k in data if k in names]
    done,jobs=set(),{}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or jobs:
            for k in todo[:]:
                if len(jobs)<args.jobs and edges[k]<=done:
                    jobs[pool.submit(one,k)]=k
                    todo.remove(k)
            if not jobs:
                raise RuntimeError("Invalid import graph "+repr(todo))
            for job in wait(jobs,return_when=FIRST_COMPLETED).done:
                k=jobs.pop(job)
                job.result()
                done.add(k)
    if args.only:
        print("Partial build of",len(done),"modules.",flush=True)
        return
    if data!=sources():
        raise RuntimeError("Sources changed during audit. Please rerun.")
    print("Compiled or imported",len(done),"modules.",flush=True)
    b.env["LEAN_NUM_THREADS"]=str(args.jobs)
    log=call([b.checker,"-v",*PARTS],b.out,b.env)
    print(log,flush=True)
    found=set(re.findall(r"^replaying ([\w.]+)",log,re.M))
    expected={k.replace("/",".") for k in done}
    if found!=expected:
        raise RuntimeError("Unexpected replay set "+repr(found^expected))
    print("PASS: leanchecker replayed all",len(found),"maintained modules.",flush=True)
    if args.forest:
        link(args.forest.resolve(),b,deps)

def link(forest,b,deps):
    if not (forest/"Forest/Final.olean").is_file():
        raise RuntimeError("Run Kernel/replay.py --game on all leaves first")
    for k,src in sources().items():
        path=b.out/(k+".lean")
        if not path.is_file() or path.read_bytes()!=src or not path.with_suffix(".olean").is_file():
            raise RuntimeError("Recompile this module before linking: "+k)
    # Require the same maintained statements in both trusted build trees.
    for folder in ("Stitch","Numeric","Packed","Kernel"):
        for code in (forest/folder).glob("*.lean"):
            ref=ROOT/folder/code.name
            if ref.is_file() and code.read_text(encoding="utf-8-sig")!=ref.read_text(encoding="utf-8-sig"):
                raise RuntimeError("Different source used in forest for "+code.name)
    env=b.env.copy()
    env["LEAN_PATH"]=os.pathsep.join(str(d) for d in [forest,b.out]+deps)
    target=forest/"Forest/Conclusion.lean"
    target.write_bytes((ROOT/"Kernel/Conclusion.lean.in").read_bytes())
    log=call([b.lean,"-j1","-DwarningAsError=true","-o","Forest/Conclusion.olean",
              "Forest/Conclusion.lean"],forest,env)
    print(log,flush=True)
    expected={"allLeaves","static_1794","game_1794","execution_1794","rational_1794",
              "bit_cost_1794","circuits_1794","advice_1794","length_1794","dense_1794",
              "uniform_1794","uniform_dense_1794","direct_1794","tape_solver_of_evaluator_1794",
              "evaluator_1794","tape_solver_1794","tape_dense_1794"}
    ax=re.findall(r"'Stitch\.Kernel\.Replay\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",log)
    if {k for k,_ in ax}!=expected:
        raise RuntimeError("Incomplete list of axiom reports")
    for k,v in ax:
        extra={a.strip() for a in v.split(",")}-{"propext","Classical.choice","Quot.sound"}
        if extra:
            raise RuntimeError(f"Unexpected axiom in {k}: {extra}")
    print("PASS: all 17 declarations use only standard kernel axioms.",flush=True)

if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf8")
    sys.stderr.reconfigure(encoding="utf8")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--bin",type=Path)
    p.add_argument("--packages",type=Path,default=ROOT/".lake/packages")
    p.add_argument("--base",type=Path,help="Reuse trusted Stitch, Numeric, Feedback and OracleCost builds")
    p.add_argument("--forest",type=Path,help="Kernel/replay.py output including Forest.Final")
    p.add_argument("-j","--jobs",type=int,default=1)
    p.add_argument("--only",nargs="+",help="Compile selected modules and dependencies only")
    p.add_argument("--link-only",action="store_true",help="Use an audited build and a complete trusted forest")
    p.set_defaults(replay=False)
    build(p.parse_args())
