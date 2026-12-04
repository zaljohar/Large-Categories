#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=verification-internal-category
mkdir -p "$log"
rm -f "$log/INTERNAL_CATEGORY_CHECKPOINT_PASS.txt"
sha256sum -c verification/category-kernel/source.sha256 | tee "$log/baseline-integrity.log"
sha256sum -c composition-table-source.sha256 | tee "$log/table-source-integrity.log"
sha256sum -c internal-category-source.sha256 | tee "$log/new-source-integrity.log"
if ! sha256sum -c frozen.sha256 > "$log/frozen-integrity.log" 2>&1; then
  echo 'WARNING: inherited frozen manifest mismatch; final certification is blocked.' >&2
fi
lake build MLEST.InternalCategoryOfCategories 2>&1 | tee "$log/build.log"
lake env lean --trust=0 AuditExactCompositionTable.lean 2>&1 | tee "$log/table-axioms.log"
lake env lean --trust=0 AuditInternalCategory.lean 2>&1 | tee "$log/axioms.log"
lake env leanchecker-paranoid MLEST.InternalCategoryOfCategories 2>&1 | tee "$log/paranoid.log"
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-internal-category')
for f in ['build.log','table-axioms.log','axioms.log','paranoid.log']:
    if re.search(r'\berror:|sorryAx|declaration uses .sorry.',(p/f).read_text()):
        raise SystemExit('Elaboration error or admission in '+f)
for audit, report in [('AuditExactCompositionTable.lean','table-axioms.log'),('AuditInternalCategory.lean','axioms.log')]:
    out=(p/report).read_text()
    for name in re.findall(r'^#print axioms (\S+)',Path(audit).read_text(),re.M):
        m=re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",out,re.M)
        if not m: raise SystemExit('Missing theorem dependency report: '+name)
        extra={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
        if extra: raise SystemExit(f'Unapproved axioms in {name}: {extra}')
(p/'INTERNAL_CATEGORY_CHECKPOINT_PASS.txt').write_text('Internal Cat2 and self-objecthood checkpoint: native Lean and paranoid checker. Not the expanded consistency theorem, not five locks or seven semantic audits.\n')
PY
