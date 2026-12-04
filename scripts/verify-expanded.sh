#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/check-expanded-kernel.sh
bash scripts/check-expanded-semantics.sh
bash scripts/check-expanded-export.sh
cat verification-expanded/status.tsv
echo 'Full certification remains pending the sandboxed Comparator and independent expanded semantic audit.' >&2
exit 1
