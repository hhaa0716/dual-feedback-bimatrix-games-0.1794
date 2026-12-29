"""Replay the optional full Lean proof using native_decide in isolated modules."""
from concurrent.futures import ThreadPoolExecutor
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
COUNT = 78188
BLOCK = 2048
RANGES = [(i, min(i+BLOCK, COUNT)) for i in range(0, COUNT, BLOCK)]
DLL = {"win32":".dll", "darwin":".dylib", "linux":".so"}
PLUGIN = ["Stitch/CoverList", "Numeric/Core", "Numeric/Formula",
          "Numeric/Check", "Numeric/Decode", "Numeric/Sound", "Optional/Chunk"]
NATIVE = "_native.native_decide.ax_1_1"


def chunks(folder, witness):
    """Strip the two-byte framing and pack each block as a Lean string."""
    h = sha256()
    with witness.open("rb") as stream:
        for k, (lo, hi) in enumerate(RANGES):
            def read(n):
                b = stream.read(n)
                if len(b) != n:
                    raise ValueError("Truncated frame")
                h.update(b)
                return b
            buf = b"".join(read(6*int.from_bytes(read(2), "little")) for _ in range(hi-lo))
            # Split on groups of six zero BYTES before converting the rest to hexadecimal.
            s = "zz".join(x.hex() for x in buf.split(bytes(6)))
            tag = f"Block{k:03d}"
            (folder/(tag+".hex")).write_bytes(s.encode("ascii"))
            (folder/(tag+".lean")).write_text(f"""import Optional.Chunk

namespace Stitch.IntCert.Native

private def data{k:03d} : String := include_str "{tag}.hex"

theorem block{k:03d} : Passed {lo} {hi} :=
  passed data{k:03d} (by native_decide)

#print axioms block{k:03d}

end Stitch.IntCert.Native
""", encoding="utf-8")
            print(f"Prepared {tag} [{lo}, {hi})", flush=True)
        if stream.read(1):
            raise ValueError("Trailing data")
    print("Witness bytes", witness.stat().st_size, "SHA-256", h.hexdigest(), flush=True)


def prove_blocks(out, workers, execute):
    expect = set()
    for k in range(len(RANGES)):
        expect.add(f"block{k:03d}."+NATIVE)

    def prove(k):
        name = f"Optional/Block{k:03d}"
        started = time.monotonic()
        res = execute("lean", "-j1", "-DwarningAsError=true",
                      "--plugin="+str(out/("Optional_Chunk"+DLL[sys.platform])),
                      "-o", out/(name+".olean"), out/(name+".lean"), cwd=out)
        if f"block{k:03d}."+NATIVE not in res:
            raise RuntimeError("Missing native_decide dependency for " + name)
        print(f"Verified {name} in {time.monotonic()-started:.1f}s", res.strip(), flush=True)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(prove, range(len(RANGES))))

    def combine(lo, hi):
        if hi == lo+1:
            return f"block{lo:03d}"
        mid = (lo+hi)//2
        return f"(join {combine(lo,mid)} {combine(mid,hi)} (by decide))"

    all_file = out/"Optional/All.lean"
    all_file.write_text("".join(f"import Optional.Block{k:03d}\n" for k in range(len(RANGES)))+f"""
namespace Stitch.IntCert.Native

theorem allBlocks : Passed 0 {COUNT} :=
  {combine(0,len(RANGES))}

#print axioms allBlocks
end Stitch.IntCert.Native
""", encoding="utf-8")
    res = execute("lean", "-j1", "-DwarningAsError=true", "-o", all_file.with_suffix(".olean"),
                  all_file, cwd=out)
    print(res, flush=True)
    found = set(re.findall(r"block\d+\._native\.native_decide\.ax_\d+_\d+", res))
    if found != expect:
        raise RuntimeError("Unexpected native_decide dependencies: " + repr(expect ^ found))


def generate(out, execute, serial):
    """Use the original proposer for arbitrary numbers consumed by Lean."""
    ext = ".exe" if os.name == "nt" else ""
    getter = out/("leaves"+ext)
    proposer = out/("propose"+ext)
    boxes = out/"leaves.txt"
    witness = out/"witnesses.bin"
    execute("lean", "-j2", "-c", out/"Numeric/Main.c", "Numeric/Main.lean")
    execute("leanc", "-O3", *(out/(n+".c") for n in PLUGIN[:5]), out/"Numeric/Main.c",
            "-o", getter)
    print(execute(getter, "--leaves", boxes), flush=True)
    omp = [] if serial else ["-fopenmp"]
    execute("g++", "-std=c++17", "-ftrapv", "-O3", *omp, "Numeric/export.cpp", "-o", proposer)
    print(execute(proposer, "certificate/mesh.txt", boxes, witness), flush=True)
    return witness


def test_rejection(out, execute):
    """Mutate the first endpoint and require rejection by the same test."""
    first = out/"Optional/Block000.hex"
    with first.open("rb") as f:
        data = f.read(2)
        bad = (b"01" if data == b"00" else b"00") + f.read()
    (out/"bad.hex").write_bytes(bad)
    (out/"Negative.lean").write_text("""import Optional.Chunk
open Stitch.IntCert.Native
private def changed : String := include_str "bad.hex"
example : test 0 2048 changed = false := by native_decide
""", encoding="utf-8")
    execute("lean", "-j1", "-DwarningAsError=true",
            "--plugin="+str(out/("Optional_Chunk"+DLL[sys.platform])),
            out/"Negative.lean", cwd=out)
    print("Rejected altered first endpoint in Block000", flush=True)


def check_axioms(res, name):
    m = re.search(re.escape(f"'Stitch.IntCert.Native.{name}'") + r" depends on axioms:\s*\[([^\]]*)\]", res)
    if not m:
        raise RuntimeError("Missing axiom listing")
    actual = {n.strip().split("Stitch.IntCert.Native.")[-1] for n in m[1].split(",")}
    expected = {"propext", "Classical.choice", "Quot.sound"} | {
        f"block{i:03d}."+NATIVE for i in range(len(RANGES))}
    if expected != actual:
        raise RuntimeError("Unexpected axiom set " + repr(expected ^ actual))
    print("Confirmed exact axiom list for", name, flush=True)


def check_game(out, build, execute):
    """Apply the checked result using the main formalization built separately."""
    if not (build/"Stitch/RationalGame.olean").is_file():
        raise RuntimeError("Missing Stitch.RationalGame. Build the ordinary modules first.")
    if not (out/"Optional/Accepted.olean").is_file():
        raise RuntimeError("Missing Optional.Accepted. Run this script without --link-only first.")
    # Supply missing modules without shadowing the proof's own integer checker.
    local = set(PLUGIN) | {"Stitch/Static", "Stitch/Cover"}
    for part in ("Numeric", "Stitch"):
        for f in (build/part).glob("*.olean"):
            if part+"/"+f.stem not in local:
                shutil.copyfile(f, out/part/f.name)
    res = execute("lean", "-j1", "-o", out/"Optional/AllGames.olean", "Optional/AllGames.lean")
    print(res, flush=True)
    for decl in ("static_1794", "game_1794", "execution_1794", "rational_1794"):
        check_axioms(res, decl)
    result = execute("leanchecker", "-v", "Optional.AllGames")
    print(result, flush=True)
    if "replaying Optional.AllGames" not in result:
        raise RuntimeError("Missing AllGames replay")
    print("PASS: finite-game theorem linked with the same native_decide dependencies.", flush=True)


def check_result(out, execute):
    for name in ("Stitch/Static", "Stitch/Cover", "Optional/Accepted"):
        res = execute("lean", "-j2", "-o", out/(name+".olean"), name+".lean")
        print(res, flush=True)
    check_axioms(res, "accepted")
    result = execute("leanchecker", "-v", "Optional")
    print(result, flush=True)
    found = set(re.findall(r"^replaying (Optional\.\w+)", result, re.M))
    expected = {"Optional.Chunk", "Optional.All", "Optional.Accepted"} | {
        f"Optional.Block{k:03d}" for k in range(len(RANGES))}
    if expected != found:
        raise RuntimeError("Unexpected replay set " + repr(expected ^ found))
    print("PASS: accepted covers", COUNT, "leaves with", len(RANGES),
          "native_decide dependencies. Kernel replay retains these axioms.", flush=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new build directory, about 4 GB")
    parser.add_argument("--bin", type=Path, help="Lean 4.33.1 toolchain bin directory")
    parser.add_argument("--packages", type=Path, default=ROOT/".lake/packages",
                        help="Lake packages with pinned Mathlib cache")
    parser.add_argument("--build", type=Path, help="link AllGames using the main build/lib/lean directory")
    parser.add_argument("--link-only", action="store_true",
                        help="link AllGames using an already checked --out and --build")
    parser.add_argument("--witness", type=Path, help="reuse framed input instead of building it")
    parser.add_argument("--serial", action="store_true", help="disable OpenMP for g++")
    parser.add_argument("-j", type=int, default=4, help="concurrent native_decide blocks")
    args = parser.parse_args()
    if args.j < 1 or sys.platform not in DLL:
        parser.error("Require -j >= 1 and Linux, macOS or Windows")
    out = args.out.resolve()
    if "=" in str(out):
        parser.error("Lean plugin paths cannot contain '='")
    deps = [p.resolve() for p in args.packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
    if not any((p/"Mathlib").is_dir() for p in deps):
        parser.error("Point --packages to Lake packages with the pinned Mathlib cache")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_CC", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_PATH"] = str(out)
    env["LEAN_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = str(args.j)
    ext = ".exe" if os.name == "nt" else ""
    lean = args.bin.resolve()/("lean"+ext) if args.bin else shutil.which("lean")
    if not lean:
        parser.error("Point --bin to the pinned toolchain")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], cwd=ROOT, env=env,
                                         encoding="utf8").strip())
    env["PATH"] = str(prefix/"bin") + os.pathsep + env["PATH"]
    if os.name != "nt":
        key = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
        env[key] = os.pathsep.join([str(prefix/"lib/lean"), str(prefix/"lib"), env.get(key, "")])

    def execute(tool, *args, cwd=ROOT):
        if tool in ("lean", "leanc", "leanchecker"):
            tool = prefix/"bin"/(tool+ext)
        p = subprocess.run([tool, *args], env=env, cwd=cwd, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
        if p.returncode or "sorryAx" in p.stdout or "declaration uses 'sorry'" in p.stdout:
            raise RuntimeError(f"{tool} {args} failed ({p.returncode})\n"+p.stdout)
        return p.stdout

    version = execute("lean", "--version")
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        parser.error("Lean 4.33.1 release required")
    print(version.strip(), flush=True)
    if args.link_only:
        if not args.build:
            parser.error("--link-only requires --build")
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out] + deps)
        check_game(out, args.build.resolve(), execute)
        return
    out.mkdir(parents=True, exist_ok=False)
    for part in ("Stitch", "Numeric", "Optional"):
        (out/part).mkdir()
    sources = []
    for name in PLUGIN:
        code = (ROOT/(name+".lean")).read_bytes()
        print(sha256(code).hexdigest(), name+".lean", flush=True)
        sources.append(out/(name+".c"))
        print(execute("lean", "-j2", "-o", out/(name+".olean"), "-c", sources[-1],
                      name+".lean"), end="", flush=True)
    flags = [] if os.name == "nt" else ["-fPIC"]
    execute("leanc", "-O3", "-DLEAN_EXPORTING", "-shared", *flags, *sources, "-o",
            out/("Optional_Chunk"+DLL[sys.platform]))
    witness = args.witness.resolve() if args.witness else generate(out, execute, args.serial)
    chunks(out/"Optional", witness)
    test_rejection(out, execute)
    prove_blocks(out, args.j, execute)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out] + deps)
    check_result(out, execute)
    if args.build:
        check_game(out, args.build.resolve(), execute)


if __name__ == "__main__":
    main()
