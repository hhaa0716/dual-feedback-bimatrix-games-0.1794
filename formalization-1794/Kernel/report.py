"""Inspect the complete fast-mode cache. This inventory is supplementary to kernel checking."""
import argparse
import json
from pathlib import Path
import re
from assemble import Grid, COUNT
from replay import digest

def report(a):
    grid = Grid(a.leaves or a.out / "leaves.txt", a.size)
    root = a.out / "Forest"
    lines = ["First Last A B  SHA256 of generated Lean source                              Axioms",
             "The four indices are inclusive. Leaf numbers start at 1, A and B at 0.",
             "P = propext, Q = Quot.sound, C = Classical.choice"]
    symbols = {"propext": "P", "Quot.sound": "Q", "Classical.choice": "C"}
    total = 0
    for part in grid.blocks:
        obj = root / (part.tag + ".olean")
        src = obj.with_suffix(".lean")
        item = json.loads(obj.with_suffix(".json").read_bytes())
        if digest(src) != item["source"] or digest(obj) != item["output"]:
            raise ValueError(f"Changed artifact {part.tag}")
        with src.open("rb") as f:
            if b"import Packed.FastTest" not in f.read(200):
                raise ValueError(f"Expected fast-mode source {part.tag}")
            f.seek(max(0, src.stat().st_size - 20000))
            count = f.read().split(b"theorem shard")[-1].count(b"cons leaf")
        if count != part.hi - part.lo or total != part.lo:
            raise ValueError(f"Count or interval mismatch {part.tag}")
        pattern = r"'Stitch\.Kernel\.Replay\.shard" + part.label + r"' depends on axioms:\s*\[([^\]]*)\]"
        axioms = re.findall(pattern, item["log"])
        if len(axioms) != 1:
            raise ValueError(f"No unique axiom report for {part.tag}")
        used = "".join(sorted(symbols[t.strip()] for t in axioms[0].split(",")))
        total += count
        lines.append(f"{part.lo+1:05d} {part.hi:05d} {part.a:02d} {part.b:02d} {item['source']} {used}")
    if total != COUNT or not (root/"All.olean").exists():
        raise ValueError("Missing full aggregation")
    print("\n".join(lines))
    print(f"Complete inventory of {total} leaves in {len(grid.blocks)} shards.")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--leaves", type=Path)
    p.add_argument("--size", type=int, default=40)
    report(p.parse_args())
