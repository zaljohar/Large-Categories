#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification-composition-table
log=verification-composition-table
rm -f "$log/COMPOSITION_CHECKPOINT_PASS.txt"
sha256sum -c verification/category-kernel/source.sha256 | tee "$log/baseline-integrity.log"
sha256sum -c composition-table-source.sha256 | tee "$log/new-source-integrity.log"
if sha256sum -c frozen.sha256 > "$log/frozen-integrity.log" 2>&1; then
  echo 'Frozen manifest matches.'
else
  echo 'WARNING: original frozen manifest mismatch; final certification remains blocked.' >&2
fi
lake build MLEST.AuxiliaryCompositionTable 2>&1 | tee "$log/build.log"
lake env lean --trust=0 AuditExactCompositionTable.lean 2>&1 | tee "$log/axioms.log"
lake env leanchecker-paranoid MLEST.AuxiliaryCompositionTable 2>&1 | tee "$log/paranoid.log"
python3 - <<'PY'
import re
from pathlib import Path
base = Path('verification-composition-table')
for f in ('build.log','axioms.log','paranoid.log'):
    if re.search(r'\berror:|sorryAx|declaration uses .sorry.', (base/f).read_text()):
        raise SystemExit(f'Proof admission or elaboration error in {f}')
roots = ['MixedTableSyntax.Reading.compile_correct', 'MixedTableSyntax.tableQuery_correct',
         'GroundArrayData.ground_tableLaw', 'CountableStageDiagram.frame_hasCompositionTable',
         'exists_countable_frame_with_composition_table', 'exists_countable_set_category_with_table']
report = (base/'axioms.log').read_text()
for root in roots:
    name = 'MLEST.Reference.' + root
    m = re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", report,re.M)
    if not m:
        raise SystemExit(f'Missing axiom report: {name}')
    extra = {a.strip() for a in (m.group(1) or '').split(',') if a.strip()} - {'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f'Unapproved axioms in {name}: {extra}')
(base/'COMPOSITION_CHECKPOINT_PASS.txt').write_text('Two-level exact-table checkpoint checked by native Lean and leanchecker-paranoid. NOT the full expanded consistency theorem, NOT five locks, NOT seven semantic audits.\n')
PY
