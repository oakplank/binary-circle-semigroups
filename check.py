"""Build the paper's Lean sources with pinned dependencies and check their axiom reports."""

import argparse
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "proof"
MODULES = """
MissingInterval Digits LmpWords LmpDimension LmpAlphabet LmpBlocks LmpShift LmpJoin
LmpLevels LmpHead LmpCircle SemiPieces SemiSum SemiClock SemiDimension SemiQuestion
SemiCriterion SemiLiteral Yu13 Yu13V1 Paper
""".split()
PREFIX = "CantorTransfers.Semi."
REQUIRED = {PREFIX + name for name in (
    "proper_full_dimension_semigroup", "literal_closed_piece", "Yu13.arxiv_iff_free",
    "Yu13.arxiv_closed_piece", "Yu13.arxiv_positive_piece", "Yu13.arxiv_conjecture_1_3",
    "Yu13.half_is_zero_subsequence", "Yu13.halving_counterexample",
    "Yu13.v1_spectral_gap_counterexample", "third_test", "explicit_family", "positive_digit_rule",
)}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_inputs():
    sums = {}
    for line in (PROOF / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ", 1)
        if sha256((PROOF / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Changed proof input: {name}")
        sums[name] = digest
    expected = {m + ".lean" for m in MODULES} | {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
    if set(sums) != expected:
        raise SystemExit("The list of proof inputs differs from the manifest.")


def libraries(project, fetch):
    lock = json.loads((PROOF / "lake-manifest.json").read_bytes())
    other = json.loads((project / "lake-manifest.json").read_bytes())
    pin = (PROOF / "lean-toolchain").read_text().strip()
    if other["packages"] != lock["packages"] or (project / "lean-toolchain").read_text().strip() != pin:
        raise SystemExit("The dependency project has different pins.")
    version = subprocess.check_output(["lean", "--version"], cwd=PROOF, text=True).strip()
    if f"version {pin.rsplit(':v', 1)[1]}," not in version:
        raise SystemExit(f"Wrong compiler: {version}")
    print(version, flush=True)
    if fetch:
        imports = set()
        for module in MODULES:
            source = (PROOF / (module + ".lean")).read_text(encoding="utf-8")
            imports.update(re.findall(r"^import (Mathlib(?:\.[\w.]+)*)$", source, re.M))
        subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=project, check=True)
    result = []
    for dep in lock["packages"]:
        package = project / other["packagesDir"] / dep["name"]
        actual = subprocess.check_output(["git", "-C", str(package), "rev-parse", "HEAD"], text=True).strip()
        if actual != dep["rev"]:
            raise SystemExit(f"Wrong revision for {dep['name']}")
        result.append(str(package / ".lake/build/lib/lean"))
    print(f"Verified all {len(result)} dependency revisions.", flush=True)
    return result


def build(directory, libs):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), *libs]))
    reports = {}
    for module in MODULES:
        print(f"Checking {module}", flush=True)
        command = ["lean", "-Dpp.fullNames=true", "-DwarningAsError=true", f"--root={PROOF}",
                   "-o", str(directory / (module + ".olean")), module + ".lean"]
        run = subprocess.run(command, cwd=PROOF, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        print(run.stdout, end="", flush=True)
        if run.returncode or "sorryAx" in run.stdout or "warning:" in run.stdout:
            raise SystemExit(f"Failed in {module}.")
        for name, names in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout, re.M):
            axioms = {s.strip() for s in names.split(",") if s.strip()}
            if axioms - ALLOWED:
                raise SystemExit(f"Additional axioms for {name}: {axioms - ALLOWED}")
            reports[name] = axioms
        for name in re.findall(r"^'([^']+)' does not depend on any axioms", run.stdout, re.M):
            reports[name] = set()
    if missing := REQUIRED - reports.keys():
        raise SystemExit(f"Missing endpoint reports: {sorted(missing)}")
    print(f"Verified {len(MODULES)} modules, {len(REQUIRED)} required declarations, "
          f"and {len(reports)} distinct axiom reports.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path, help="reuse an installed dependency cache with matching pins")
    parser.add_argument("--keep-objects", type=Path, help="keep fresh objects in a new directory")
    args = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    check_inputs()
    project = args.mathlib_project.resolve() if args.mathlib_project else PROOF
    libs = libraries(project, not args.mathlib_project)
    if args.keep_objects:
        path = args.keep_objects.resolve()
        path.mkdir()
        context = nullcontext(str(path))
    else:
        context = TemporaryDirectory(prefix="binary-circle-")
    with context as output:
        build(Path(output), libs)
