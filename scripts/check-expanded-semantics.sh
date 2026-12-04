#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logs=verification-expanded/semantic
mkdir -p "$logs"
rm -f "$logs/LOCAL-PASS.txt"

lake env lean --trust=0 AuditExpandedSemantics.lean 2>&1 | tee "$logs/axioms.log"
python3 - "$logs" <<'PY'
from hashlib import sha256
from pathlib import Path
import re
import sys

logs = Path(sys.argv[1])
entries = [line.split() for line in Path("frozen.sha256").read_text().splitlines()]
for digest, name in entries:
    path = Path(name)
    original = Path("verification/Specification.original") if name == "MLEST/Specification.lean" else path
    if sha256(original.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Frozen original digest mismatch: {original}")
    if original != path:
        normalized = original.read_bytes().replace(
            b"import Mathlib\n",
            b"import Mathlib.ModelTheory.Satisfiability\n"
            b"import Mathlib.ModelTheory.Encoding\n"
            b"import Mathlib.ModelTheory.Ultraproducts\n"
            b"import Mathlib.Order.Filter.Ultrafilter.Basic\n"
            b"import Mathlib.Data.Set.Countable\n"
            b"import Mathlib.Data.Finset.Sort\n"
            b"import Mathlib.Tactic.DeriveCountable\n",
            1,
        ).replace(b".below", b".belowLevel")
        if normalized != path.read_bytes():
            raise SystemExit(f"Unexpected change beyond the import and name normalization: {path}")
print("Frozen originals and exact compatibility normalization verified.")

expected = re.findall(r"^#print axioms (\S+)\s*$", Path("AuditExpandedSemantics.lean").read_text(), re.M)
reports = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    (logs / "axioms.log").read_text(), re.M,
)
if len(reports) != len(expected):
    raise SystemExit("Missing or extra Lean axiom reports")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for short, (full, axioms) in zip(expected, reports):
    if not full.endswith("." + short):
        raise SystemExit(f"Expected {short}, received {full}")
    if set(filter(None, map(str.strip, axioms.split(",")))) - allowed:
        raise SystemExit(f"Unexpected dependency: {full}: {axioms}")
PY
printf '%s\n' 'Local expanded semantic evidence and source provenance checks passed.' > "$logs/LOCAL-PASS.txt"
