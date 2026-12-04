#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=verification-arithmetic-seeds
mkdir -p "$log"
rm -f "$log/ARITHMETIC_SEED_CHECKPOINT_PASS.txt"
sha256sum -c verification/category-kernel/source.sha256 | tee "$log/baseline-integrity.log"
sha256sum -c composition-table-source.sha256 | tee "$log/table-integrity.log"
sha256sum -c internal-category-source.sha256 | tee "$log/internal-cat-integrity.log"
sha256sum -c functor-category-source.sha256 | tee "$log/functor-integrity.log"
sha256sum -c concrete-cylinder-source.sha256 | tee "$log/new-integrity.log"
sha256sum -c cylinder-coherence-source.sha256 | tee "$log/coherence-integrity.log"
sha256sum -c pair-filler-source.sha256 | tee "$log/pair-filler-integrity.log"
python3 scripts/check-cylinder-index-maps.py | tee "$log/finite-index.log"
python3 scripts/check-pair-filler-mixed.py | tee "$log/mixed-index.log"
sha256sum -c triple-filler-source.sha256 | tee "$log/triple-filler-integrity.log"
python3 scripts/check-triple-filler-faces.py | tee "$log/triple-face.log"
if ! sha256sum -c frozen.sha256 > "$log/frozen-integrity.log" 2>&1; then
  echo 'WARNING: inherited frozen manifest mismatch; final certification is blocked.' >&2
fi
sha256sum -c arithmetic-seed-source.sha256 | tee "$log/arithmetic-seed-integrity.log"
lake build MLEST.ArithmeticSeedCheckpoint 2>&1 | tee "$log/build.log"
lake env lean --trust=0 AuditArithmeticSeeds.lean 2>&1 | tee "$log/axioms.log"
lake env leanchecker-paranoid MLEST.GroundArithmeticSeeds 2>&1 | tee "$log/paranoid-category.log"
lake env leanchecker-paranoid MLEST.ArithmeticSeedCheckpoint 2>&1 | tee "$log/paranoid-products.log"
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-arithmetic-seeds')
for f in ['build.log','axioms.log','paranoid-category.log','paranoid-products.log']:
    if re.search(r'\berror:|sorryAx|declaration uses .sorry.',(p/f).read_text()):
        raise SystemExit('Elaboration error or admission in '+f)
out=(p/'axioms.log').read_text()
for name in re.findall(r'^#print axioms (\S+)',Path('AuditArithmeticSeeds.lean').read_text(),re.M):
    m=re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",out,re.M)
    if not m: raise SystemExit('Missing theorem dependency report: '+name)
    extra={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
    if extra: raise SystemExit(f'Unapproved axioms in {name}: {extra}')
(p/'ARITHMETIC_SEED_CHECKPOINT_PASS.txt').write_text('Arithmetic-seed checkpoint only: seeded ground arrays, term relationalization and conditional lower-stage Z2 coding. No proof of transferred HasZ2, HasFirstPA, higher-level assembly or expanded consistency. Not five locks or seven semantic audits; frozen mismatch still blocks final certification if present.\n')
PY
