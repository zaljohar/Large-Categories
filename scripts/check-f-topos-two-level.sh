#!/usr/bin/env bash
# Replay the F-topos endpoint and its mathematical specification.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
evidence="$PWD/verification-f-topos"
out=$(realpath -m "${1:-$evidence/replay}")
mkdir -p "$out"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

printf 'check\tstatus\texit\n' >"$out/status.tsv"
failed=0
run() {
  local name=$1
  shift
  local result=0
  "$@" >"$out/$name.log" 2>&1 || result=$?
  if ((result == 0)); then
    printf '%s\tPASS\t0\n' "$name" | tee -a "$out/status.tsv"
  else
    printf '%s\tFAIL\t%d\n' "$name" "$result" | tee -a "$out/status.tsv"
    failed=1
  fi
  return "$result"
}

module=MLEST.UniformTopos.FToposEndpoint
target=MLEST.HUInfinity.f_topos_two_level_from_ER
run source-integrity sha256sum -c "$evidence/source.sha256" || exit 1
run toolchain lake env lean --version || exit 1
run kernel-build lake build "+$module:olean" || exit 1
run trust-zero lake env lean --trust=0 MLEST/UniformTopos/FToposEndpoint.lean || exit 1
run semantic-groups lake env lean --trust=0 AuditFTopos.lean || exit 1
run paranoid lake env leanchecker-paranoid "$module" || true

baseline=(propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)

export_solution() {
  lake env leanexport "$module" -- "$target" "${baseline[@]}" >"$1"
}
run proof-export export_solution "$scratch/solution.ndjson" || exit 1
run proof-export-repeat export_solution "$scratch/repeated.ndjson" || exit 1
run reproducibility cmp "$scratch/solution.ndjson" "$scratch/repeated.ndjson" || true
(cd "$scratch" && sha256sum solution.ndjson repeated.ndjson) >"$out/exports.sha256"

cp "$evidence/comparator/FToposReference.lean" "$scratch/"
export_reference() {
  lake env bash -euc '
    cd "$1"
    shift
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean --trust=0 -o FToposReference.olean FToposReference.lean
    leanexport FToposReference -- "$@" >challenge.ndjson
  ' bash "$scratch" "$target" "${baseline[@]}"
}
if run reference-export export_reference; then
  run comparator lake comparator --config "$evidence/comparator/config.json" \
    --challenge-from-export "$scratch/challenge.ndjson" \
    --solution-from-export "$scratch/solution.ndjson" || true
fi

run lean4lean lake env lean4lean --config:recDepth=250000 --config:inductiveFuel=50000 \
  --import "$scratch/solution.ndjson" || true
run con-leche lake env con-leche --verified --jobs=2 "$scratch/solution.ndjson" || true
run con-ron lake env con-ron --verified --jobs=2 "$scratch/solution.ndjson" || true
run nanoda lake env nanoda_bin verification-mrppt/nanoda.json <"$scratch/solution.ndjson" || true
exit "$failed"
