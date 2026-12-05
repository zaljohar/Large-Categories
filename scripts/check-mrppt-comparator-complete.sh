#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export COMPARATOR_BWRAP="${COMPARATOR_BWRAP:-$(command -v bwrap)}"
ulimit -s 65536

logs="$PWD/verification-mrppt-complete/comparator"
reference="$(mktemp -d)"
trap 'rm -rf "$reference"' EXIT
lake build MLEST.MRPPT.Complete
cp "$logs/MRPPTCompleteReference.lean" "$reference/"
targets=(
  MLEST.MRPPT.complete_mrppt_of_expanded MLEST.MRPPT.expanded_model_with_complete_mrppt
  propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
lake env bash -euo pipefail -c '
  reference="$1"; shift
  cd "$reference"
  export LEAN_PATH="$reference:$LEAN_PATH"
  lean --trust=0 -o MRPPTCompleteReference.olean MRPPTCompleteReference.lean
  leanexport MRPPTCompleteReference -- "$@"
' bash "$reference" "${targets[@]}" > "$reference/challenge.ndjson" 2> "$logs/reference-build.log"
printf '%s\n' 'Reference compiled and exported successfully with the pinned toolchain.' >> "$logs/reference-build.log"
lake env leanexport MLEST.MRPPT.Complete -- "${targets[@]}" > "$reference/solution.ndjson"
(cd "$reference" && sha256sum challenge.ndjson solution.ndjson) > "$logs/exports.sha256"
set +e
lake comparator --paranoid --config "$logs/config.json" \
  --challenge-from-export "$reference/challenge.ndjson" \
  --solution-from-export "$reference/solution.ndjson" 2>&1 | tee "$logs/comparator.log"
result=${PIPESTATUS[0]}
printf 'Comparator exit code: %s\n' "$result" > "$logs/status.log"
exit "$result"
