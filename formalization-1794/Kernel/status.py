"""Inventory interrupted runs. An inventory is not a theorem."""
from argparse import ArgumentParser
from pathlib import Path
from assemble import Grid, COUNT
from replay import digest
import json

def ranges(intervals):
    result=[]
    for lo,hi in intervals:
        if result and result[-1][1]==lo:
            result[-1]=(result[-1][0],hi)
        else:
            result.append((lo,hi))
    return " ".join(str(lo+1) if hi==lo+1 else f"{lo+1}-{hi}" for lo,hi in result) or "none"

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--leaves",type=Path)
    p.add_argument("--size",type=int,default=16)
    p.add_argument("--mode",choices=["packed","scalar","fast"],default="packed")
    p.add_argument("--hash",action="store_true",help="also check saved sources and binaries")
    args=p.parse_args()
    g=Grid(args.leaves or args.out/"leaves.txt",args.size)
    folder=args.out/"Forest"
    done=[]
    missing=[]
    replayed=[]
    for s in g.blocks:
        src=folder/(s.tag+".lean")
        obj=src.with_suffix(".olean")
        path=src.with_suffix(".json")
        if path.exists() and src.exists() and obj.exists():
            meta=json.loads(path.read_text(encoding="utf-8"))
            if not args.hash or (digest(src)==meta["source"] and digest(obj)==meta["output"]):
                with src.open("rb") as f:
                    prefix=f.read(200)
                    mode="fast" if b"import Packed.FastTest" in prefix else "packed" if b"import Packed.Check" in prefix else "scalar"
                    # Read the theorem suffix to distinguish partial last shards
                    # from older runs with a different grouping.
                    f.seek(max(0,src.stat().st_size-15000))
                    suffix=f.read().split(b"theorem shard")[-1]
                if args.mode==mode and suffix.count(b"cons leaf")==s.hi-s.lo:
                    done.append((s.lo,s.hi))
                    if meta["replay"]:
                        replayed.append((s.lo,s.hi))
                    continue
        missing.append((s.lo,s.hi))
    print("Stored shard files",len(done),"/",len(g.blocks))
    print("Stored leaf proofs",sum(h-l for l,h in done),"/",COUNT)
    print("Individually replayed",sum(h-l for l,h in replayed))
    print("Covered rows",ranges(done))
    print("Remaining rows",ranges(missing))
    print("This inventory does not recheck the upstream dependency graph or combine proofs.")
    print("Use replay.py without --rows to resume and assemble the entire forest.")

if __name__=="__main__":
    main()

