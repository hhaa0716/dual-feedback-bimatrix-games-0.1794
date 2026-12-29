"""Compile the Lean 4.33.1 numeric checker and replay the integer witnesses.

The C++ proposer is used only in full mode. A pre-generated trace for the
tightest box is enough to run --tight-only without g++ or OpenMP.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Stitch/CoverList", "Numeric/Core", "Numeric/Formula",
           "Numeric/Check", "Numeric/Decode", "Numeric/Main"]
LEAF_HASH = "60efccea6f8af764fec7d4ea495277be8ec1b1fd1972cfe44f9c06a0462aa4bf"
TIGHT = "-55331791684802170568/11016000000000000000000000"
EXT = ".exe" if os.name == "nt" else ""


def encode_trace(path):
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    if len(rows[0]) != 6 or len(rows[1]) != 44 or any(len(r) != 201 for r in rows[2:]):
        raise ValueError("Unexpected shape of tight.txt")
    words = rows[0] + rows[1] + [x for row in rows[2:] for x in row[3:]]
    return len(words).to_bytes(2, "little") + b"".join(
        x.to_bytes(6, "little") for x in words)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean 4.33.1 toolchain bin directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tight-only", action="store_true", help="Omit the full replay")
    mode.add_argument("--kernel-only", action="store_true", help="Replay the Tight proof and dependencies")
    parser.add_argument("--serial", action="store_true", help="Build the proposer without OpenMP")
    parser.add_argument("-j", type=int, default=5, help="Lean workers and OpenMP threads")
    parser.add_argument("--leaves", type=Path, help="Also compare with this list from cross.cpp")
    parser.add_argument("--scratch", type=Path, help="Parent directory of the temporary build")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    with TemporaryDirectory(dir=args.scratch) as directory:
        tmp = Path(directory).resolve()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        env["LEAN_NUM_THREADS"] = env["OMP_NUM_THREADS"] = str(args.j)
        if args.bin:
            env["PATH"] = str(args.bin.resolve()) + os.pathsep + env["PATH"]

        def tool(name):
            if args.bin:
                return args.bin.resolve() / (name + EXT)
            return shutil.which(name) or name

        def call(*command, capture=False, reject=False):
            result = run(command, cwd=ROOT, env=env, text=True, encoding="utf-8",
                         errors="replace", stdout=PIPE if capture or reject else None,
                         stderr=STDOUT if capture or reject else None)
            if reject:
                if result.returncode == 0 or not any(
                    token in result.stdout for token in
                    ["Rejected leaf", "Truncated frame", "Trailing frame"]):
                    raise RuntimeError("Expected a rejection\n" + result.stdout)
            elif result.returncode:
                raise RuntimeError(f"{command} failed\n{result.stdout or ''}")
            return result.stdout

        version = call(tool("lean"), "--version", capture=True)
        print(version.strip(), flush=True)
        if "version 4.33.1" not in version:
            raise RuntimeError("This replay is pinned to Lean 4.33.1")
        (tmp / "Stitch").mkdir()
        (tmp / "Numeric").mkdir()
        if args.kernel_only:
            modules = [*MODULES[:-1], "Numeric/Sound", "Numeric/Tight"]
            for name in modules:
                call(tool("lean"), "-j2", "-o", (tmp / name).with_suffix(".olean"), name + ".lean")
            for name in modules:
                call(tool("leanchecker"), "-v", name.replace("/", "."))
            print("Kernel replay passed for the tight leaf", flush=True)
            return
        sources = []
        for name in MODULES:
            stem = tmp / name
            sources.append(stem.with_suffix(".c"))
            call(tool("lean"), "-j2", "-c", sources[-1], "-o", stem.with_suffix(".olean"),
                 name + ".lean")
        check = tmp / ("check" + EXT)
        call(tool("leanc"), "-O3", *sources, "-o", check)
        boxes = tmp / "leaves.txt"
        call(check, "--leaves", boxes)
        lines = boxes.read_text(encoding="ascii")
        digest = sha256(lines.encode("ascii")).hexdigest()
        if len(lines.splitlines()) != 78188 or digest != LEAF_HASH:
            raise RuntimeError("Unexpected covering tree")
        print("Ordered leaf SHA-256 (LF)", digest, flush=True)
        if args.leaves:
            if lines != args.leaves.read_text(encoding="ascii"):
                raise RuntimeError("Order or endpoints differ from --leaves")
            print("External ordered leaf list matches", flush=True)

        tight = tmp / "tight.bin"
        frame = encode_trace(ROOT / "certificate/tight.txt")
        tight.write_bytes(frame)
        result = call(check, "--tight", tight, capture=True)
        print(result, end="", flush=True)
        if TIGHT not in result or "PASS" not in result:
            raise RuntimeError("Unexpected tight-box result")

        def change(index, value):
            k = 2 + 6*index
            return frame[:k] + value.to_bytes(6, "little") + frame[k+6:]

        cases = {
            "wrong endpoint": change(0, 10500001),
            "non-unit mass": change(6, 0),
            "out-of-range multiplier": change(50, 2**48-1),
            "zero multipliers": frame[:302] + bytes(len(frame)-302),
            "missing control": (2228).to_bytes(2, "little") + frame[2:-198*6],
            "truncation": frame[:-1],
            "trailing data": frame + b"\x00"
        }
        for description, bad in cases.items():
            tight.write_bytes(bad)
            call(check, "--tight", tight, reject=True)
            print("Rejected", description, flush=True)
        if args.tight_only:
            return

        proposer = tmp / ("propose" + EXT)
        flags = [] if args.serial else ["-fopenmp"]
        call("g++", "-std=c++17", "-O3", "-ftrapv", *flags, "Numeric/export.cpp",
             "-o", proposer)
        data = tmp / "witnesses.bin"
        call(proposer, "certificate/mesh.txt", boxes, data)
        print("Witness bytes", data.stat().st_size, flush=True)
        call(check, "--full", data)


if __name__ == "__main__":
    main()
