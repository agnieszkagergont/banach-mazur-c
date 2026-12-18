"""Recompile the project from source and check every requested axiom report."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parents[1]
os.chdir(root)
sources = [Path("BMCK.lean"), *sorted(Path("BMCK").glob("*.lean"))]
graph = {}
targets = set()
for p in sources:
    text = p.read_text(encoding="utf-8")
    imports = re.findall(r"^import\s+(BMCK\.[\w.]+)", text, re.M)
    graph[p] = [Path(module.replace(".", "/") + ".lean") for module in imports]
    targets.update(re.findall(r"^#print axioms\s+([\w.']+)", text, re.M))
root_checks = {
    "KP.feasible", "MixedTails.Model.average_of_tails", "MixedTails.Model.large_lower",
    "Forest.main", "Forest.columnFormula", "Forest.manyToOne",
    "Forest.exactTwo", "Audit.both_intervals", "MixedTails.exact_three",
    "MixedTails.Model.averaged_witness", "MixedTails.Model.shifted_bound",
}
if not root_checks <= targets:
    sys.exit(f"Missing axiom checks: {sorted(root_checks - targets)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
if "version 4.19.0," not in version:
    sys.exit("Use the toolchain pinned in lean-toolchain.")
with tempfile.TemporaryDirectory(prefix="bmck-") as build:
    env = os.environ.copy()
    env["LEAN_PATH"] = build + os.pathsep + env.get("LEAN_PATH", "")
    for p in TopologicalSorter(graph).static_order():
        dest = Path(build) / p.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {p}", flush=True)
        out = subprocess.run(
            ["lean", "--trust=0", "-j4", "-o", str(dest), str(p)],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        if out.stdout:
            print(out.stdout, end="", flush=True)
        if (
            out.returncode
            or "sorryAx" in out.stdout
            or "declaration uses 'sorry'" in out.stdout
        ):
            sys.exit(f"Failed: {p}")
        for name, axioms in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", out.stdout
        ):
            extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
            if extra:
                sys.exit(f"Unexpected axioms in {name}: {sorted(extra)}")
            found.add(name)
if targets - found:
    sys.exit(f"Missing reports: {sorted(targets - found)}")
print(f"OK: {len(sources)} project modules and {len(found)} distinct axiom reports.")
