#!/usr/bin/env bash
# Re-run the archived expanded-model Comparator policy, with real Bubblewrap.
# Never fall back to an unsandboxed run; only the official successful verdict counts.
set -euo pipefail
cd "$(dirname "$0")/.."
project="$PWD"
out="$project/verification-expanded/lock1-rerun"
mkdir -p "$out"
rm -f "$out/PASS.txt" "$out/verdict.tsv" "$out/exports.sha256" "$out/challenge.ndjson" "$out/core-comparator.ndjson" "$out/comparator.log"
phase=preflight
finish() {
  local rc="${1:-$?}"
  if (( rc != 0 )); then
    rm -f "$out/PASS.txt"
    printf 'lock\tstatus\tstage\texit\n1\tNOT_PASSED\t%s\t%s\n' "$phase" "$rc" > "$out/verdict.tsv"
  fi
}
trap finish EXIT
exec > >(tee "$out/run.log") 2>&1
sha256sum -c corrected-expanded-source.sha256
sha256sum -c verification-expanded/comparator/lock1-inputs.sha256
# Do not use the historical executable-spec hash directly: check the original
# frozen file, then verify the exact documented compatibility transformation.
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
for line in Path('frozen.sha256').read_text().splitlines():
    digest, name = line.split()
    p = Path(name)
    orig = Path('verification/Specification.original') if name == 'MLEST/Specification.lean' else p
    assert sha256(orig.read_bytes()).hexdigest() == digest, f'Frozen original mismatch: {orig}'
    if p != orig:
        expected = orig.read_bytes().replace(b'import Mathlib\n',
            b'import Mathlib.ModelTheory.Satisfiability\n'
            b'import Mathlib.ModelTheory.Encoding\n'
            b'import Mathlib.ModelTheory.Ultraproducts\n'
            b'import Mathlib.Order.Filter.Ultrafilter.Basic\n'
            b'import Mathlib.Data.Set.Countable\n'
            b'import Mathlib.Data.Finset.Sort\n'
            b'import Mathlib.Tactic.DeriveCountable\n', 1).replace(b'.below', b'.belowLevel')
        assert p.read_bytes() == expected, 'Unexpected executable-spec difference'
print('Frozen originals and exact compatibility normalization verified.')
PY
lean --version | tee "$out/lean-version.log"
grep -Fq 'version 4.36.0' "$out/lean-version.log"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$out/lean-version.log"
lake --version
# Override any inherited sandbox wrapper with the actual installed executable.
export COMPARATOR_BWRAP="$(command -v bwrap)"
test -x "$COMPARATOR_BWRAP"
"$COMPARATOR_BWRAP" --version
phase=sandbox_preflight
"$COMPARATOR_BWRAP" --unshare-all --die-with-parent --ro-bind / / --dev /dev --proc /proc -- /bin/true
ulimit -s 65536
phase=build
lake build MLEST.FinalExpandedSoundnessCore 2>&1 | tee "$out/build.log"
sha256sum -c corrected-expanded-source.sha256
# Make the reference genuinely separate from the solution olean path. It imports
# the unchanged expanded semantic specification, not the constructed model.
reference=$(mktemp -d)
trap 'rc=$?; rm -rf "$reference"; finish "$rc"' EXIT
mkdir -p "$reference/MLEST"
cp MLEST/Specification.lean MLEST/CompositionArithmetic.lean "$reference/MLEST/"
cp verification-expanded/comparator/ExpandedReference.lean "$reference/"
cp verification-expanded/comparator/config.json "$out/config.json"
# Include the primitive inventory required by Lake 4.36.0 on both sides.
# In particular, the previous log reported a missing semiOutParam.
targets=(
  MLEST.Reference.FinalExpanded.expanded_model_exists
  propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
phase=reference_export
lake env bash -euo pipefail -c '
  project="$1"; reference="$2"; out="$3"; shift 3
  # Resolve paths while still in the project root, and allow only pinned Lake
  # package oleans, not the project solution oleans. Lean core uses its sysroot.
  package_path=$(python3 - "$project" <<"PY"
import os, sys
from pathlib import Path
packages = (Path(sys.argv[1]) / ".lake/packages").resolve()
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep)
         if p and Path(p).resolve().is_relative_to(packages)]
assert any("/mathlib/" in p for p in paths), "Pinned Mathlib path missing"
print(os.pathsep.join(paths))
PY
  )
  cd "$reference"
  export LEAN_PATH="$reference:$package_path"
  lean --trust=0 -o MLEST/Specification.olean MLEST/Specification.lean
  lean --trust=0 -o MLEST/CompositionArithmetic.olean MLEST/CompositionArithmetic.lean
  lean --trust=0 -o ExpandedReference.olean ExpandedReference.lean
  leanexport ExpandedReference -- "$@" > "$out/challenge.ndjson"
' bash "$project" "$reference" "$out" "${targets[@]}" 2>&1 | tee "$out/reference-build.log"
phase=solution_export
lake env leanexport MLEST.FinalExpandedSoundnessCore -- "${targets[@]}" > "$out/core-comparator.ndjson"
test -s "$out/challenge.ndjson"
test -s "$out/core-comparator.ndjson"
(cd "$out" && sha256sum challenge.ndjson core-comparator.ndjson config.json > exports.sha256 && sha256sum -c exports.sha256)
phase=comparator
lake comparator --paranoid --config "$out/config.json" \
  --challenge-from-export "$out/challenge.ndjson" \
  --solution-from-export "$out/core-comparator.ndjson" 2>&1 | tee "$out/comparator.log"
# Fail closed even if a wrapper or future change emits a misleading exit code.
if grep -Eiq 'sandbox disabled|not trustworthy|rejected the solution' "$out/comparator.log"; then
  echo 'Comparator reported an unacceptable verdict or disabled sandbox' >&2
  exit 1
fi
for checker in 'Lean default' 'Lean paranoid' lean4lean nanoda con-leche con-ron; do
  grep -Fq "$checker kernel accepts the solution" "$out/comparator.log"
done
grep -Fq 'Your solution is okay!' "$out/comparator.log"
phase=integrity_after_run
sha256sum -c corrected-expanded-source.sha256
sha256sum -c verification-expanded/comparator/lock1-inputs.sha256
(cd "$out" && sha256sum -c exports.sha256)
printf 'lock\tstatus\ttarget\n1\tPASS\tMLEST.Reference.FinalExpanded.expanded_model_exists\n' > "$out/verdict.tsv"
printf '%s\n' 'Official sandboxed Comparator --paranoid accepted the expanded model target.' > "$out/PASS.txt"
