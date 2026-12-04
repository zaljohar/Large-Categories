#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification-expanded
rm -f verification-expanded/PASS.txt
# Separate scope: the historical verification of MLEST.exists_model is not
# evidence for this extension, and is not modified by this script.
cat > verification-expanded/status.tsv <<'STATUS'
check	status	reason
Kernel	NOT_RUN	New source not yet elaborated
Five locks	NOT_RUN	No concrete expanded proof export
S1	NOT_RUN	Independent expanded syntax translation not completed
S2	NOT_RUN	Independent expanded axiom fidelity not completed
S3	NOT_RUN	Expanded reference schema transfer not completed
S4	NOT_RUN	All level-2 axioms and L1 induction drafted; arithmetic, table and expanded endpoint incomplete
S5	NOT_RUN	L1 induction draft not elaborated; expanded arithmetic and reference induction bridge incomplete
S6	BLOCKED	Inherited frozen specification hash mismatch; no final theorem dependency report
S7	NOT_RUN	Expanded reference soundness endpoint not completed
STATUS
sha256sum -c frozen.sha256
bash scripts/check-expanded-progress.sh
# This intentionally fails closed even if every intermediate theorem builds.
# A future completed version must replace the gate with the actual frozen
# endpoint, independent comparator exports and expanded S1-S7 checks.
if [[ ! -f MLEST/ExpandedFinal.lean ]]; then
  echo 'BLOCKED: missing concrete expanded model theorem and reference consistency proof.' >&2
else
  echo 'BLOCKED: final endpoint and independent audit harness require separate review.' >&2
fi
exit 1
