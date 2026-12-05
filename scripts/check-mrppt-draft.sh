#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification-mrppt
sha256sum -c corrected-expanded-source.sha256 | tee verification-mrppt/baseline-hashes.log
sha256sum -c mrppt-draft-source.sha256 | tee verification-mrppt/draft-hashes.log
# This is an initial compilation/axiom audit, NOT an independent comparator
# or a claim to have run the old five locks on the new theorem.
lake build MLEST MLEST.MRPPT.Final MLEST.MRPPT.FiniteCoproducts MLEST.MRPPT.Subobjects MLEST.MRPPT.RegularEpimorphisms MLEST.MRPPT.ParameterNaturality 2>&1 | tee verification-mrppt/build.log
lake env lean --trust=0 AuditMRPPT.lean 2>&1 | tee verification-mrppt/axioms.log
lake env lean --trust=0 AuditMRPPTCoverage.lean 2>&1 | tee verification-mrppt/coverage-axioms.log
if grep -E '\bsorryAx\b|declaration uses .sorry.|\berror:' verification-mrppt/build.log verification-mrppt/axioms.log verification-mrppt/coverage-axioms.log; then
  echo 'MRPPT audit rejected: error or unresolved proof.' >&2
  exit 1
fi
python3 - <<'PYTHON'
from pathlib import Path
import re

allowed = {"propext", "Classical.choice", "Quot.sound"}
for source, log in [("AuditMRPPT.lean", "axioms.log"),
                    ("AuditMRPPTCoverage.lean", "coverage-axioms.log")]:
    expected = re.findall(r"^#print axioms (\S+)$", Path(source).read_text(), re.M)
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        (Path("verification-mrppt") / log).read_text(), re.M)
    if [name for name, _ in reports] != expected:
        raise SystemExit(f"Unexpected declaration inventory in {log}")
    for name, axioms in reports:
        unexpected = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()} - allowed
        if unexpected:
            raise SystemExit(f"{name}: unexpected axioms {sorted(unexpected)}")
PYTHON
