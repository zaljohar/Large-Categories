#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification-expanded
rm -f verification-expanded/PASS.txt
sha256sum -c expanded-draft.sha256
lake build MLEST
for module in CompositionArithmetic ShiftTransport ShiftCertification ArithmeticTransport TwoLevelCertification EnlargementWithCopy AdvanceWithAgreement NamedPreservation MixedTable TwoLevelCompletion ReservoirHull ReservoirMatching FixedEnumeration FiniteUniversalSeed EnlargementWithRange GroundStageChain GroundReservoirMatching GroundMixedTable OrderHullShift GroundArrays OrderedCylinder FiniteSupportShift NestedLabels AuxiliaryArrays CountableAuxiliaryShift AuxiliaryStageLaws AuxiliaryAssignment AuxiliaryUC AuxiliaryInclusion AuxiliaryOpenFormula AuxiliaryFiniteSets AuxiliarySchema AuxiliaryQuery AuxiliarySeparation AuxiliaryUniformity AuxiliaryInduction; do
  lake env lean --trust=0 -o ".lake/build/lib/lean/MLEST/$module.olean" "MLEST/$module.lean"
done
lake env lean --trust=0 AuditExpandedProgress.lean | tee verification-expanded/progress-axioms.log
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-expanded/progress-axioms.log').read_text()
if re.search(r'\berror:|sorryAx|declaration uses .sorry.',p):
    raise SystemExit('ERROR or proof admission in progress report')
allowed={'propext','Classical.choice','Quot.sound'}
reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",p,re.M)
expected=re.findall(r'^#print axioms (\S+)',Path('AuditExpandedProgress.lean').read_text(),re.M)
seen={n for n,_ in reports}
if set(expected)-seen:
    raise SystemExit(f'Missing axiom reports: {set(expected)-seen}')
for n, ax in reports:
    extra={x.strip() for x in ax.split(',') if x.strip()}-allowed
    if extra: raise SystemExit(f'{n}: unpermitted axioms {extra}')
print('Intermediate theorem dependency checks only; not certification of expanded consistency.')
PY
