"""Build every local module in an empty temporary directory and replay its declarations.
Run after a Mathlib cache is present in .lake/packages, or point --packages at
a prebuilt Lake packages directory. Requires Lean 4.33.1 and Python >= 3.9.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile

sys.stdout.reconfigure(encoding="utf-8")
sys.stderr.reconfigure(encoding="utf-8")

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--packages", type=Path, default=root / ".lake" / "packages")
parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
parser.add_argument("-j", type=int, default=2)
args = parser.parse_args()
ext = ".exe" if os.name == "nt" else ""
def tool(name):
    if args.bin:
        return str((args.bin / (name + ext)).resolve())
    return shutil.which(name) or name

def run(cmd, env):
    p = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode or "sorryAx" in p.stdout or "declaration uses 'sorry'" in p.stdout:
        raise RuntimeError(str(cmd[0]) + " failed\n" + p.stdout)
    return p.stdout

def replay(tmp):
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    deps = [p.resolve() for p in args.packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
    if not any((p / "Mathlib").is_dir() for p in deps):
        raise SystemExit("Missing Mathlib cache. Run lake update and lake exe cache get.")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [tmp] + deps)
    v = run([tool("lean"), "--version"], env)
    print(v.strip(), flush=True)
    if "version 4.33.1" not in v:
        raise RuntimeError("The audit is pinned to Lean 4.33.1")
    (tmp / "Stitch").mkdir()
    (tmp / "Numeric").mkdir()
    sources = [Path("Stitch.lean")] + sorted(Path("Stitch").glob("*.lean")) + sorted(Path("Numeric").glob("*.lean"))
    need = {}
    for f in sources:
        b = (root / f).read_bytes()
        code = b.decode("utf-8-sig")
        need[f] = {Path(s.replace(".", "/") + ".lean")
                   for s in re.findall(r"^import ((?:Stitch|Numeric)\.\w+)", code, re.M)}

    def build(f):
        print(hashlib.sha256((root / f).read_bytes()).hexdigest(), f.as_posix(), flush=True)
        return run([tool("lean"), "-j2", "-o", str(tmp / f.with_suffix(".olean")), str(f)], env)
    done, jobs = set(), {}
    with ThreadPoolExecutor(max_workers=args.j) as pool:
        while need or jobs:
            for f in list(need):
                if len(jobs) < args.j and need[f] <= done:
                    jobs[pool.submit(build, f)] = f
                    del need[f]
            if not jobs:
                raise RuntimeError("Invalid import graph " + repr(need))
            for task in wait(jobs, return_when=FIRST_COMPLETED).done:
                f = jobs.pop(task)
                print("Compiled", f.as_posix(), flush=True)
                print(task.result(), flush=True)
                done.add(f)
    print("All", len(done), "modules compiled. Running leanchecker -v Stitch Numeric", flush=True)
    check = run([tool("leanchecker"), "-v", "Stitch", "Numeric"], env)
    print(check, flush=True)
    found = set(re.findall(r"^replaying ((?:Stitch|Numeric)(?:\.\w+)*)", check, re.M))
    expected = {f.with_suffix("").as_posix().replace("/", ".") for f in done}
    if found != expected:
        raise RuntimeError("Unexpected replay set: " + repr(found ^ expected))
    print("PASS:", len(done), "modules compiled and replayed.", flush=True)

if __name__ == "__main__":
    os.chdir(root)
    with tempfile.TemporaryDirectory() as t:
        replay(Path(t))

