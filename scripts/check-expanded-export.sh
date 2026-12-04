#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logs=verification-expanded/full
mkdir -p "$logs"
rm -f "$logs/LOCAL-PASS.txt"
ulimit -s 65536

lake build MLEST.FinalExpandedSoundness
targets=(
  MLEST.Reference.FinalExpanded.two_level_exists
  MLEST.Reference.FinalExpanded.expanded_model_exists
  MLEST.Reference.FinalExpanded.expanded_model_with_categories
  MLEST.Reference.FinalExpanded.expanded_reference_consistent
)
export_file=$(mktemp)
trap 'rm -f "$export_file"' EXIT
lake env leanexport MLEST.FinalExpandedSoundness -- "${targets[@]}" > "$export_file"
sha256sum < "$export_file" > "$logs/export.sha256"

lake env con-leche --verified --jobs=2 "$export_file" 2>&1 | tee "$logs/con-leche.log"
lake env con-ron --verified --jobs=2 "$export_file" 2>&1 | tee "$logs/con-ron.log"
lake env nanoda_bin "$logs/nanoda.json" < "$export_file" 2>&1 | tee "$logs/nanoda.log"
lake env lean4lean --import "$export_file" 2>&1 | tee "$logs/lean4lean.log"
printf '%s\n' 'All four external checkers accepted the full endpoint export.' > "$logs/LOCAL-PASS.txt"
