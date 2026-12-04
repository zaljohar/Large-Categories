#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=verification-first-pa-seed
mkdir -p "$log"
rm -f "$log/FIRST_PA_SEED_PASS.txt"
sha256sum -c verification/category-kernel/source.sha256 > "$log/baseline-integrity.log"
for manifest in composition-table-source.sha256 internal-category-source.sha256 functor-category-source.sha256 concrete-cylinder-source.sha256 cylinder-coherence-source.sha256 pair-filler-source.sha256 triple-filler-source.sha256 arithmetic-seed-source.sha256 ground-z2-source.sha256 named-arithmetic-source.sha256 stage-arithmetic-source.sha256 arithmetic-graph-extraction-source.sha256 first-pa-seed-source.sha256; do
  sha256sum -c "$manifest" >> "$log/source-integrity.log"
done
if ! sha256sum -c frozen.sha256 > "$log/frozen-integrity.log" 2>&1; then
  echo 'WARNING: inherited frozen manifest mismatch; final certification is blocked.' >&2
fi
python3 scripts/check-arithmetic-prefix.py | tee "$log/prefix-tests.log"
lake build MLEST.FirstPASeedArrays 2>&1 | tee "$log/build.log"
lake env lean --trust=0 AuditFirstPASeed.lean 2>&1 | tee "$log/axioms.log"
lake env leanchecker-paranoid MLEST.FirstFiniteArithmetic 2>&1 | tee "$log/paranoid-names.log"
lake env leanchecker-paranoid MLEST.FirstPASeedArrays 2>&1 | tee "$log/paranoid-schemas.log"
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-first-pa-seed')
for f in ['build.log','axioms.log','paranoid-names.log','paranoid-schemas.log']:
    if re.search(r'\berror:|sorryAx|declaration uses .sorry.',(p/f).read_text()):
        raise SystemExit('Elaboration error or admission in '+f)
out=(p/'axioms.log').read_text()
for name in re.findall(r'^#print axioms (\S+)',Path('AuditFirstPASeed.lean').read_text(),re.M):
    m=re.search(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",out,re.M)
    if not m: raise SystemExit('Missing theorem dependency report: '+name)
    extra={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'}
    if extra: raise SystemExit(f'Unapproved axioms in {name}: {extra}')
(p/'FIRST_PA_SEED_PASS.txt').write_text('Intermediate checkpoint: HasFirstPA at the finite/universal seed and exact native FirstSum/FirstProduct queries. Does not establish HasFirstPA at the shifted stage, higher-level assembly, final consistency, five locks or seven semantic audits.\n')
PY
