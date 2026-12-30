"""Build the main 0.1794 paper or the archived 0.19835 paper with XeLaTeX."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lang", choices=("zh", "en"), default="zh",
                        help="edition to build (default: zh)")
    parser.add_argument("--version", choices=("0.1794", "0.19835"), default="0.1794",
                        help="paper version (default: 0.1794)")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    engine = shutil.which("xelatex")
    if engine is None:
        raise SystemExit("XeLaTeX is missing. See REPRODUCING.md for the TeX requirements.")

    if args.version == "0.1794":
        tex = root / "paper-0.1794" / f"Bimatrix-0.1794-{args.lang.upper()}.tex"
        output = tex.with_suffix(".pdf")
    else:
        folder = "paper-en" if args.lang == "en" else "paper"
        tex = root / folder / "paper.tex"
        output = root / f"{folder}.pdf"

    with tempfile.TemporaryDirectory(prefix=".paper-build-", dir=root) as tmp:
        build_dir = Path(tmp)
        command = [
            engine, "-no-shell-escape", "-halt-on-error", "-file-line-error",
            "-interaction=nonstopmode", f"-output-directory={build_dir}", tex.name,
        ]
        previous = None
        for number in range(1, 5):
            run = subprocess.run(
                command, cwd=tex.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if run.returncode:
                raise SystemExit(run.stdout.decode("utf-8", errors="replace")[-6000:])
            references = tuple(
                (p.name, p.read_bytes()) for p in sorted(build_dir.iterdir())
                if p.suffix in {".aux", ".out", ".toc"}
            )
            if references == previous:
                break
            previous = references
        else:
            raise SystemExit("Cross-references did not stabilize in four XeLaTeX runs.")

        log = (build_dir / tex.with_suffix(".log").name).read_bytes()
        issue = re.search(
            rb"Missing character:.*|There were undefined (?:references|citations).*|"
            rb"(?:Reference|Citation) [^\n]+ undefined.*|.*multiply defined.*",
            log,
        )
        if issue:
            raise SystemExit(issue.group().decode("utf-8", errors="replace"))

        (build_dir / tex.with_suffix(".pdf").name).replace(output)
    print(f"Built {output.relative_to(root)} in {number} XeLaTeX runs.")


if __name__ == "__main__":
    main()
