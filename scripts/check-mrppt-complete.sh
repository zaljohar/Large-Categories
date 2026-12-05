#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
logs=verification-mrppt-complete
mkdir -p "$logs"
# Existing checkpoint evidence remains untouched.
sha256sum -c corrected-expanded-source.sha256 | tee "$logs/baseline-hashes.log"
sha256sum -c mrppt-draft-source.sha256 | tee "$logs/checkpoint-hashes.log"
sha256sum -c mrppt-completion-source.sha256 | tee "$logs/completion-hashes.log"
sha256sum -c mrppt-complete-source.sha256 | tee "$logs/complete-hashes.log"
lake build MLEST MLEST.MRPPT.Complete 2>&1 | tee "$logs/build.log"
lake env lean --trust=0 AuditMRPPTComplete.lean 2>&1 | tee "$logs/axioms.log"
if grep -E '\bsorryAx\b|declaration uses .sorry.|\berror:' "$logs/build.log" "$logs/axioms.log"; then
  echo 'Rejected: unresolved proof or error.' >&2; exit 1
fi
python3 - <<'PY'
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
expected=re.findall(r'^#print axioms (\S+)$',Path('AuditMRPPTComplete.lean').read_text(),re.M)
reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",Path('verification-mrppt-complete/axioms.log').read_text(),re.M)
assert [n for n,_ in reports]==expected,'Axiom inventory does not match'
for name,axs in reports:
    unexpected={a.strip() for a in axs.split(',') if a.strip()}-allowed
    assert not unexpected,(name,unexpected)
print('New axiom inventory accepted.')
PY
# Optional independent kernel replays, after the ordinary build is green.
if [[ "${1:-}" == --replay || "${1:-}" == --replay-kernels ]]; then
  lake env leanchecker-paranoid MLEST.MRPPT.Complete 2>&1 | tee "$logs/paranoid.log"
  lake env leanexport MLEST.MRPPT.Complete -- \
    MLEST.MRPPT.complete_mrppt_of_expanded MLEST.MRPPT.expanded_model_with_complete_mrppt > "$logs/full-export.ndjson"
  sha256sum "$logs/full-export.ndjson" > "$logs/full-export.sha256"
  lake env con-leche --verified --jobs=2 "$logs/full-export.ndjson" 2>&1 | tee "$logs/con-leche.log"
  lake env con-ron --verified --jobs=2 "$logs/full-export.ndjson" 2>&1 | tee "$logs/con-ron.log"
  lake env nanoda_bin verification-mrppt/nanoda.json < "$logs/full-export.ndjson" 2>&1 | tee "$logs/nanoda.log"
  lake env lean4lean --import "$logs/full-export.ndjson" 2>&1 | tee "$logs/lean4lean.log"
  if [[ "${1:-}" == --replay ]]; then
    bash scripts/check-mrppt-comparator-complete.sh
  fi
fi
