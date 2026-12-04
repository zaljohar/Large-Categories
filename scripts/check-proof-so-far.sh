#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification-checkpoint
rm -f verification-checkpoint/INTERMEDIATE_PASS.txt
sha256sum -c checkpoint-source.sha256 | tee verification-checkpoint/source-integrity.log
# The original frozen manifest is independently reported, not rewritten.
if sha256sum -c frozen.sha256 > verification-checkpoint/frozen-integrity.log 2>&1; then
  echo 'Frozen manifest matches.'
else
  echo 'WARNING: frozen manifest mismatch; final certification remains blocked.' >&2
fi
cat verification-checkpoint/frozen-integrity.log
bash scripts/check-expanded-progress.sh 2>&1 | tee verification-checkpoint/build.log
lake env lean --trust=0 -o .lake/build/lib/lean/MLEST/ProofSoFar.olean MLEST/ProofSoFar.lean 2>&1 | tee verification-checkpoint/entrypoint.log
lake env lean --trust=0 AuditProofSoFar.lean 2>&1 | tee verification-checkpoint/axioms.log
python3 - <<'PY'
from pathlib import Path
import re
base = Path('verification-checkpoint')
for f in ['build.log', 'entrypoint.log', 'axioms.log']:
    if re.search(r'\berror:|sorryAx|declaration uses .sorry.', (base / f).read_text()):
        raise SystemExit(f'Proof admission or elaboration error in {f}')
p = (base / 'axioms.log').read_text()
match = re.search(r"^'MLEST\.ProofSoFar\.model_exists' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", p, re.M)
if not match:
    raise SystemExit('Missing endpoint axiom report')
extra = {a.strip() for a in (match.group(1) or '').split(',') if a.strip()} - {'propext','Classical.choice','Quot.sound'}
if extra:
    raise SystemExit(f'Unapproved axioms: {extra}')
(base / 'INTERMEDIATE_PASS.txt').write_text('Intermediate two-level theorem checked. NOT expanded consistency, NOT five locks, NOT seven semantic audits.\n')
PY
