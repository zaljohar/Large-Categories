#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logs=verification-mrppt-complete
mkdir -p "$logs"
sha256sum -c corrected-expanded-source.sha256 > "$logs/semantic-frozen.log"
lean --version | tee "$logs/semantic-toolchain.log"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$logs/semantic-toolchain.log"
python3 - <<'PY' | tee "$logs/semantic-dependencies.log"
import json
import subprocess
from pathlib import Path
manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    cwd = Path(manifest["packagesDir"], package["name"])
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=cwd, text=True).strip()
    dirty = subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=cwd, text=True)
    if package["type"] != "git" or rev != package["rev"] or dirty:
        raise SystemExit(f"Dependency differs from manifest: {package['name']}")
    print(package["name"], rev)
PY
lake build MLEST.MRPPT.Complete MLEST.FinalExpandedSoundness > "$logs/semantic-build.log" 2>&1
lake env lean --trust=0 AuditMRPPTSemantics.lean | tee "$logs/semantic-lean.log"
python3 - "$logs" <<'PY'
import re
import sys
from pathlib import Path

source = Path("AuditMRPPTSemantics.lean").read_text()
log = Path(sys.argv[1], "semantic-lean.log").read_text()
expected = re.findall(r"^#print axioms (\S+)$", source, re.M)
reports = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    log, re.M,
)
if [name for name, _ in reports] != expected:
    raise SystemExit("Unexpected semantic audit declaration inventory")
if re.search(r"\bsorryAx\b|declaration uses .sorry.|\berror:", log):
    raise SystemExit("Unresolved proof or error in semantic audit")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, deps in reports:
    extra = set(filter(None, (d.strip() for d in deps.split(",")))) - allowed
    if extra:
        raise SystemExit(f"{name}: unexpected axioms {sorted(extra)}")
headers = re.findall(r"^#eval IO.println \"([1-7] [^\"]+)\"$", source, re.M)
if len(headers) != 7 or any(header not in log.splitlines() for header in headers):
    raise SystemExit("Missing semantic group in Lean output")
print("Seven local semantic audit groups checked.")
PY
