"""Run both checkers and compare their full ordered lists of leaf endpoints.

Usage: python -B compare.py [directory containing verify.cpp and mesh.txt]
Requires g++ with __int128. Add --serial to omit OpenMP.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from hashlib import sha256
import argparse
import os


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=here)
    parser.add_argument("--serial", action="store_true")
    args = parser.parse_args()
    original = args.directory.resolve()
    mesh = original / "mesh.txt"
    if not mesh.is_file():
        raise FileNotFoundError(mesh)

    # Add one per-A-slice vector to the original checker, collecting the
    # approved endpoints. Each slice belongs to exactly one loop iteration.
    code = (original / "verify.cpp").read_text(encoding="utf-8")
    edits = {
        "void solve(Box x,": "vector<Box> accepted[U];\nvoid solve(Box x,",
        "v.passed++;": "accepted[c.i].push_back(x);v.passed++;",
        'ofstream tr("tight.txt");': r"""
 ofstream listfile("original.txt");
 for(const auto &slice:accepted) for(const auto &u:slice) {
    auto [l,h]=u;
    listfile<<l.a<<' '<<h.a<<' '<<l.b<<' '<<h.b<<' '<<l.z<<' '<<h.z<<'\n';
 }
 listfile.close();assert(listfile);
 ofstream tr("tight.txt");""",
    }
    for old, new in edits.items():
        if code.count(old) != 1:
            raise RuntimeError(f"Unexpected verify.cpp structure at {old!r}")
        code = code.replace(old, new)

    flags = ["g++", "-std=c++17", "-O3", "-ftrapv", "-I", original]
    if not args.serial:
        flags.append("-fopenmp")
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "mesh.txt").write_bytes(mesh.read_bytes())
        (tmp / "record.cpp").write_text(code, encoding="utf-8")
        suffix = ".exe" if os.name == "nt" else ""
        for name, src, options in [
            ("record", tmp / "record.cpp", []),
            ("cross", here / "cross.cpp", ["mesh.txt", "independent.txt"]),
        ]:
            exe = tmp / (name + suffix)
            run([*flags, src, "-o", exe], cwd=tmp, check=True)
            run([exe, *options], cwd=tmp, check=True)
        a, b = [(tmp / f"{name}.txt").read_text(encoding="ascii")
                for name in ("original", "independent")]
        if not a or a != b:
            raise RuntimeError("The ordered leaf lists differ")
        print("Identical leaf boxes:", len(a.splitlines()))
        print("Leaf endpoint SHA-256 (LF):", sha256(a.encode("ascii")).hexdigest())


if __name__ == "__main__":
    main()
