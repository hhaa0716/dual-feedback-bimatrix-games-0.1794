"""Replay selected rows of Cover.leaves by kernel reduction in Lean 4.33.1.

Examples (one-based indices, inclusive ranges):
  python -B Numeric/leaf.py 771 48258 73691
  python -B Numeric/leaf.py 771-773 --bin /path/to/lean/bin

For each selected row, generate a temporary .lean file containing only
integer witness data and the proof template below. Replay with leanchecker.
No native decision procedure or external axiom supplies the conclusion.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import shutil
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Stitch/CoverList", "Numeric/Core", "Numeric/Formula",
           "Numeric/Check", "Numeric/Decode", "Numeric/Sound"]
LEAF_HASH = "60efccea6f8af764fec7d4ea495277be8ec1b1fd1972cfe44f9c06a0462aa4bf"
EXT = ".exe" if os.name == "nt" else ""

START = """import Numeric.Sound
namespace Stitch.IntCert.Row
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Stitch.Cover (Band Box Plan lower upper mesh)

"""

PROOF = """
theorem accepted : ∃ vs, checkLeaf box mass dual = some vs := by
  apply Option.isSome_iff_exists.mp
  decide +kernel

private def selectBand {α : Type} (x : Nat) (lo : Nat)
    (f : Nat → Nat → α → List Box) : Band α → List Box
  | .last a => f lo upper a
  | .next a m rest => if x < m then f lo m a else selectBand x m f rest

private theorem select_mem {α : Type} {x lo : Nat} {t : Band α}
    {f g : Nat → Nat → α → List Box} (step : ∀ l h a, box ∈ f l h a → box ∈ g l h a)
    (h : box ∈ selectBand x lo f t) : box ∈ t.collect g lo := by
  induction t generalizing lo with
  | last a => exact step _ _ _ h
  | next a m tail ih =>
    rw [Band.collect]
    rw [selectBand] at h
    split at h
    · exact List.mem_append_left _ (step _ _ _ h)
    · exact List.mem_append_right _ (ih h)

private def cell : List Box :=
  selectBand box.a0 lower (fun a0 a1 bs =>
    selectBand box.b0 lower (fun b0 b1 zs =>
      selectBand box.z0 lower
        (fun z0 z1 (p : Plan) => p.expand ⟨a0,a1,b0,b1,z0,z1⟩) zs) bs) mesh

theorem member : Stitch.Cover.Leaf box := by
  have h : box ∈ cell := by
    apply List.mem_of_getElem? (i := cell.findIdx fun x => decide (x = box))
    decide +kernel
  unfold cell at h
  unfold Stitch.Cover.Leaf Stitch.Cover.leaves Stitch.Cover.forest
  refine select_mem ?_ h
  intro a0 a1 bs ha
  refine select_mem ?_ ha
  intro b0 b1 zs hb
  exact select_mem (fun _ _ _ hx => hx) hb

#print axioms accepted
#print axioms member
end Stitch.IntCert.Row
"""


def make_source(words):
    def seq(xs):
        return ",".join(map(str, xs))

    text = START + f"def box : Box := ⟨{seq(words[:6])}⟩\n"
    text += f"def mass : Array Int := #[{seq(words[6:50])}]\n"
    count, rest = divmod(len(words) - 50, 198)
    if rest or count not in (12, 24, 36):
        raise RuntimeError("Invalid witness shape")
    for i in range(count):
        start = 50 + 198*i
        terms = ["⟨" + seq(words[k:k+6]) + "⟩" for k in range(start, start+198, 6)]
        text += f"private def row{i} : List Dual := [\n  "
        text += ",\n  ".join(terms) + "]\n"
    text += "def dual (r t : Nat) : Dual :=\n  let row := match r with\n"
    text += "".join(f"    | {i} => row{i}\n" for i in range(count))
    text += "    | _ => []\n  row[t]?.getD ⟨0,0,0,0,0,0⟩\n"
    return text + PROOF


def row_set(specs):
    indices = set()
    for s in specs:
        parts = s.split("-")
        if len(parts) > 2 or not all(x.isdecimal() for x in parts):
            raise ValueError("Use row numbers or inclusive ranges such as 771-773")
        a, b = int(parts[0]), int(parts[-1])
        if not 1 <= a <= b <= 78188:
            raise ValueError("Expected 1 <= first <= last <= 78188")
        indices.update(range(a, b + 1))
    return sorted(indices)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", nargs="+")
    parser.add_argument("--bin", type=Path, help="Lean 4.33.1 toolchain bin directory")
    parser.add_argument("--scratch", type=Path, help="Parent of temporary build directory")
    parser.add_argument("-j", type=int, default=1, help="Concurrent leaf proofs")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    try:
        selected = row_set(args.rows)
    except ValueError as e:
        parser.error(str(e))

    with TemporaryDirectory(dir=args.scratch) as directory:
        tmp = Path(directory).resolve()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        env["LEAN_NUM_THREADS"] = "2"
        if args.bin:
            env["PATH"] = str(args.bin.resolve()) + os.pathsep + env["PATH"]

        def tool(name):
            if args.bin:
                return args.bin.resolve() / (name + EXT)
            return shutil.which(name) or name

        def call(*command, cwd=ROOT):
            local = dict(env)
            if cwd != ROOT:
                local["LEAN_PATH"] = str(cwd) + os.pathsep + local["LEAN_PATH"]
            result = run(command, cwd=cwd, env=local, text=True, encoding="utf-8",
                         errors="replace", stdout=PIPE, stderr=STDOUT)
            if result.returncode or any(s in result.stdout for s in
                                        ("sorryAx", "declaration uses 'sorry'", "ofReduceBool")):
                raise RuntimeError(f"{command} failed\n{result.stdout}")
            return result.stdout.strip()

        version = call(tool("lean"), "--version")
        print(version, flush=True)
        if "version 4.33.1" not in version:
            raise RuntimeError("This replay is pinned to Lean 4.33.1")
        (tmp / "Stitch").mkdir()
        (tmp / "Numeric").mkdir()
        for name in MODULES:
            call(tool("lean"), "-j2", "-o", (tmp / name).with_suffix(".olean"), name + ".lean")
        for name in MODULES:
            call(tool("leanchecker"), "-v", name.replace("/", "."))
        boxes = tmp / "leaves.txt"
        call(tool("lean"), "--run", "Numeric/Main.lean", "--leaves", boxes)
        lines = boxes.read_text(encoding="ascii")
        if sha256(lines.encode("ascii")).hexdigest() != LEAF_HASH:
            raise RuntimeError("Unexpected covering tree")
        lines = lines.splitlines()

        def replay_leaf(item):
            idx, words = item
            if words[:6] != list(map(int, lines[idx-1].split())):
                raise RuntimeError(f"Unexpected endpoints in row {idx}")
            with TemporaryDirectory(dir=tmp) as case:
                cwd = Path(case)
                (cwd / "Row.lean").write_text(make_source(words), encoding="utf-8")
                report = call(tool("lean"), "-j1", "-o", "Row.olean", "Row.lean", cwd=cwd)
                log = call(tool("leanchecker"), "-v", "Row", cwd=cwd)
                if "replaying Row" not in log or "Row.accepted" not in report or "Row.member" not in report:
                    raise RuntimeError(f"Missing replay evidence in row {idx}")
                return f"Row {idx} [{lines[idx-1]}] controls {(len(words)-50)//198}\n{report}\n{log}"

        proposer = tmp / ("propose" + EXT)
        call("g++", "-std=c++17", "-O3", "-ftrapv", "Numeric/export.cpp", "-o", proposer)
        data, subset = tmp / "subset.bin", tmp / "subset.txt"
        batch_size = max(16, 2*args.j)
        with ThreadPoolExecutor(max_workers=args.j) as pool:
            for first in range(0, len(selected), batch_size):
                indices = selected[first:first+batch_size]
                subset.write_text("".join(lines[i-1] + "\n" for i in indices), encoding="ascii")
                call(proposer, "certificate/mesh.txt", subset, data)
                batch = []
                with data.open("rb") as src:
                    for i in indices:
                        size = int.from_bytes(src.read(2), "little")
                        body = src.read(6*size)
                        if len(body) != 6*size:
                            raise RuntimeError(f"Truncated witness for row {i}")
                        batch.append((i, [int.from_bytes(body[k:k+6], "little")
                                          for k in range(0, len(body), 6)]))
                    if src.read(1):
                        raise RuntimeError("Extra witness data")
                for report in pool.map(replay_leaf, batch):
                    print(report, flush=True)
        print("Kernel replay passed for", len(selected), "selected leaves", flush=True)


if __name__ == "__main__":
    main()
