#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logs=verification-expanded/kernel
mkdir -p "$logs"
rm -f "$logs/PASS.txt"

lean --version | tee "$logs/lean-version.log"
grep -Fq 'version 4.36.0' "$logs/lean-version.log"
lake build MLEST.FinalExpandedSoundness 2>&1 | tee "$logs/build.log"
lake env lean --trust=0 AuditExpandedComplete.lean 2>&1 | tee "$logs/axioms.log"
ulimit -s 65536
lake env leanchecker-paranoid MLEST.FinalExpandedSoundness 2>&1 | tee "$logs/replay.log"

python3 - "$logs" <<'PY'
from pathlib import Path
import re
import sys

logs = Path(sys.argv[1])
for name in ("build.log", "axioms.log"):
    if re.search(r"\bsorryAx\b|declaration uses .sorry.", (logs / name).read_text()):
        raise SystemExit(f"Proof admission in {name}")
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    (logs / "axioms.log").read_text(), re.M))
prefix = "MLEST.Reference.FinalExpanded."
expected = {prefix + name for name in (
    "two_level_exists", "expanded_model_exists", "expanded_model_with_categories",
    "expanded_reference_consistent")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if reports.keys() != expected:
    raise SystemExit(f"Unexpected or missing endpoint reports: {sorted(reports.keys() ^ expected)}")
for endpoint, report in reports.items():
    extra = {axiom.strip() for axiom in report.split(",") if axiom.strip()} - allowed
    if extra:
        raise SystemExit(f"{endpoint}: unexpected axioms {sorted(extra)}")
PY

printf '%s\n' 'Expanded endpoints passed local build, trust-zero axiom audit and paranoid replay.' > "$logs/PASS.txt"
