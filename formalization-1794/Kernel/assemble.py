"""Generate kernel-checkable modules over the actual CoverList grid."""
from bisect import bisect_right
from dataclasses import dataclass
from pathlib import Path
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
COUNT = 78188
ROWS, COLS = 28, 34
LABEL_HASH = "60efccea6f8af764fec7d4ea495277be8ec1b1fd1972cfe44f9c06a0462aa4bf"
PRELUDE = """
namespace Stitch.Kernel.Replay
open Stitch.Cover
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

"""
END = "\nend Stitch.Kernel.Replay\n"

def box(b):
    return "⟨" + ",".join(map(str,b)) + "⟩"

def binary(op, xs):
    m = len(xs) // 2
    if m == 0:
        return xs[0]
    return f"({op} {binary(op,xs[:m])} {binary(op,xs[m:])})"

def span(xs):
    return binary("splice", [f"(once {x})" for x in xs])

@dataclass(frozen=True)
class Block:
    a: int
    b: int
    lo: int
    hi: int
    @property
    def label(self):
        return f"{self.lo + 1:05d}"
    @property
    def tag(self):
        return f"B{self.label}"

class Grid:
    def __init__(self, labels, size):
        with (ROOT/"certificate/mesh.txt").open() as f:
            axes = [list(map(int,next(f).split())) for _ in range(2)]
        data = labels.read_bytes().replace(b"\r\n",b"\n")
        if sha256(data).hexdigest() != LABEL_HASH:
            raise ValueError("The ordered list of leaf boxes does not match CoverList")
        self.boxes = [tuple(map(int,x.split())) for x in data.splitlines()]
        groups = [[[] for _ in range(COLS)] for _ in range(ROWS)]
        for k, u in enumerate(self.boxes):
            a,b = [bisect_right(axis, x)-1 for axis,x in zip(axes,u[::2])]
            groups[a][b].append(k)
        self.cells = [[[] for _ in range(COLS)] for _ in range(ROWS)]
        self.blocks = []
        k = 0
        for a, row in enumerate(groups):
            for b, cell in enumerate(row):
                if not cell or cell != list(range(k,k+len(cell))):
                    raise ValueError(f"Invalid cell {a} {b}")
                for lo in range(k,k+len(cell),size):
                    part = Block(a,b,lo,min(lo+size,k+len(cell)))
                    self.cells[a][b].append(part)
                    self.blocks.append(part)
                k += len(cell)
        if k != COUNT:
            raise ValueError(f"Wrong box count {k}")

    def layout(self, a):
        chunks = ["import Kernel.Grid", PRELUDE]
        for b, parts in enumerate(self.cells[a]):
            args, names = [], []
            cell = f"cell{a:02d}_{b:02d}"
            for part in parts:
                xs = ",\n  ".join(map(box, self.boxes[part.lo:part.hi]))
                chunks.append(f"def boxes{part.label} : List Box := [\n  {xs}]\n")
                args.append(f"    (p{part.label} : All P boxes{part.label})")
                names.append(f"p{part.label}")
            chunks.append(f"theorem {cell} (P : Box → Prop)")
            chunks.extend(args)
            chunks.append(f"    : Cell P {a} {b} :=\n  close {a} {b} {binary('join',names)} (by decide +kernel)\n")
        chunks.append(f"theorem line{a:02d} (P : Box → Prop)")
        chunks.extend(f"    (h{b} : Cell P {a} {b})" for b in range(COLS))
        chunks.append(f"    : Row P {a} :=\n  {span([f'h{b}' for b in range(COLS)])}\n")
        chunks.append(f"#print axioms line{a:02d}")
        chunks.append(END)
        return "\n".join(chunks)

    def link(self):
        chunks = [f"import Forest.L{a:02d}" for a in range(ROWS)]
        chunks += [PRELUDE,"theorem complete (P : Box → Prop)"]
        chunks.extend(f"    (h{a} : Row P {a})" for a in range(ROWS))
        chunks.append("    : ∀ B, Leaf B → P B :=\n  full "+span([f"h{a}" for a in range(ROWS)]))
        chunks += ["\n#print axioms complete",END]
        return "\n".join(chunks)


    def arithmetic(self,part,frames,packed=False,fast=False,group=False,table=False):
        extra = "import Packed.Check" if packed else ""
        predicate = "Accepted" if packed else "Checked"
        if fast:
            extra="import Packed.FastLiteral\nimport Packed.FastTest"
            predicate="Stitch.Packed.Fast.Checked"
            if group:
                extra+="\nimport Packed.FastGroup"
            if table:
                extra+="\nimport Packed.FastTable"
        chunks=[f"import Forest.L{part.a:02d}",extra,PRELUDE]
        if table:
            from Packed.tablegen import make_witness
            witness=make_witness()
        elif group:
            from Packed.groupgen import witness
        elif fast:
            from Packed.quickgen import witness
        elif packed:
            from Packed.generate import witness
        else:
            witness = scalar_witness
        for k in range(part.lo,part.hi):
            raw=frames.read(k)
            u=self.boxes[k]
            if raw[:36] != b"".join(i.to_bytes(6,"little") for i in u):
                raise ValueError(f"Box mismatch on row {k+1}")
            chunks.append(witness(k,raw,box(u)))
        proof="empty"
        for k in reversed(range(part.lo,part.hi)):
            proof=f"(cons leaf{k} {proof})"
        chunks.append(f"theorem shard{part.label} : All {predicate} boxes{part.label} :=\n  {proof}")
        chunks.append(f"#print axioms shard{part.label}")
        chunks.append(END)
        return "\n".join(chunks)

    def close_cell(self,a,b,predicate):
        parts=self.cells[a][b]
        chunks=[f"import Forest.{p.tag}" for p in parts]
        args=" ".join(f"shard{p.label}" for p in parts)
        key=f"{a:02d}_{b:02d}"
        chunks += [PRELUDE, f"theorem verified{key} : Cell {predicate} {a} {b} :=\n  cell{key} {predicate} {args}",
                   f"#print axioms verified{key}",END]
        return "\n".join(chunks)

    def joined_row(self,a,predicate):
        """Verify every cell of one complete row in the same module."""
        chunks=[f"import Forest.{p.tag}" for parts in self.cells[a] for p in parts]
        chunks.append(PRELUDE)
        for b,parts in enumerate(self.cells[a]):
            args=" ".join(f"shard{p.label}" for p in parts)
            key=f"{a:02d}_{b:02d}"
            chunks.append(f"theorem verified{key} : Cell {predicate} {a} {b} :=\n  cell{key} {predicate} {args}")
        args=" ".join(f"verified{a:02d}_{b:02d}" for b in range(COLS))
        chunks += [f"theorem verified{a:02d} : Row {predicate} {a} :=\n  line{a:02d} {predicate} {args}",
                   f"#print axioms verified{a:02d}",END]
        return "\n".join(chunks)

    def close_row(self,a,predicate):
        chunks=[f"import Forest.C{a:02d}_{b:02d}" for b in range(COLS)]
        args=" ".join(f"verified{a:02d}_{b:02d}" for b in range(COLS))
        chunks += [PRELUDE,f"theorem verified{a:02d} : Row {predicate} {a} :=\n  line{a:02d} {predicate} {args}",
                   f"#print axioms verified{a:02d}",END]
        return "\n".join(chunks)

    def close_all(self,predicate):
        chunks=["import Forest.Link"]+[f"import Forest.R{a:02d}" for a in range(ROWS)]
        args=" ".join(f"verified{a:02d}" for a in range(ROWS))
        chunks += [PRELUDE,f"theorem allLeaves : ∀ B, Leaf B → {predicate} B :=\n  complete {predicate} {args}",
                   "#print axioms allLeaves",END]
        return "\n".join(chunks)

def scalar_witness(k,raw,b):
    if len(raw) not in (6*(50+198*n) for n in (12,24,36)):
        raise ValueError(f"Wrong packet size on row {k+1}")
    mass=",".join(str(int.from_bytes(raw[i:i+6],"little")) for i in range(36,300,6))
    keys="\n  ".join(f"| {n} => 0x{raw[i:i+1188][::-1].hex()}"
                      for n,i in enumerate(range(300,len(raw),1188)))
    return f"""
private def mass{k} : Array Int := #[{mass}]
private def data{k} (k : Nat) : Nat := match k with
  {keys}
  | _ => 0
theorem leaf{k} : Checked {b} := by
  refine ⟨mass{k}, unpack data{k}, Option.isSome_iff_exists.mp ?_⟩
  decide +kernel
"""

class Frames:
    def __init__(self,path):
        self.path=path
        self.offsets=[]
        with path.open("rb") as f:
            for i in range(COUNT):
                n=6*int.from_bytes(f.read(2),"little")
                if not n:
                    raise ValueError(f"No data on row {i+1}")
                self.offsets.append((f.tell(),n))
                f.seek(n,1)
            if f.tell()!=path.stat().st_size:
                raise ValueError("Truncated or trailing data")

    def read(self,k):
        i,n=self.offsets[k]
        with self.path.open("rb") as f:
            f.seek(i)
            return f.read(n)

