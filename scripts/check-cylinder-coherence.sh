#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=verification-cylinder-coherence
mkdir -p "$log"
rm -f "$log/CYLINDER_COHERENCE_CHECKPOINT_PASS.txt"
sha256sum -c verification/category-kernel/source.sha256 | tee "$log/baseline-integrity.log"
sha256sum -c composition-table-source.sha256 | tee "$log/table-integrity.log"
sha256sum -c internal-category-source.sha256 | tee "$log/internal-cat-integrity.log"
sha256sum -c functor-category-source.sha256 | tee "$log/functor-integrity.log"
sha256sum -c concrete-cylinder-source.sha256 | tee "$log/new-integrity.log"
sha256sum -c cylinder-coherence-source.sha256 | tee "$log/coherence-integrity.log"
python3 scripts/check-cylinder-index-maps.py | tee "$log/finite-index.log"
if ! sha256sum -c frozen.sha256 > "$log/frozen-integrity.log" 2>&1; then
  echo 'WARNING: inherited frozen manifest mismatch; final certification is blocked.' >&2
fi
lake build MLEST.InternalCylinderFillerUniqueness MLEST.InternalFunctorCategory 2>&1 | tee "$log/build.log"
lake env lean --trust=0 AuditCylinderCoherence.lean 2>&1 | tee "$log/axioms.log"
lake env leanchecker-paranoid MLEST.InternalCylinderFaces 2>&1 | tee "$log/paranoid-category.log"
lake env leanchecker-paranoid MLEST.InternalCylinderFillerUniqueness 2>&1 | tee "$log/paranoid-products.log"
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-cylinder-coherence')
for f in ['build.log','axioms.log','paranoid-category.log','paranoid-products.log']:
    if re.search(r'\berror:|sorryAx|declaration uses .sorry.',(p/f).read_text()):
        raise SystemExit('Elaboration error or admission in '+f)
out=(p/'axioms.log').read_text()
for name in re.findall(r'^#print axioms (\S+)',Path('AuditCylinderCoherence.lean').read_text(),re.M):
    m=re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",out,re.M)
    if not m: raise SystemExit('Missing theorem dependency report: '+name)
    extra={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
    if extra: raise SystemExit(f'Unapproved axioms in {name}: {extra}')
(p/'CYLINDER_COHERENCE_CHECKPOINT_PASS.txt').write_text('Structural CylinderGeometry and at-most-one pair filler checked. Pair filler existence and triple filler existence remain outstanding; HasCylinderGeometry is not certified. Not the expanded model-existence theorem, not five locks or seven semantic audits.\n')
PY
