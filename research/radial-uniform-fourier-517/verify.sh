#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
dir=research/radial-uniform-fourier-517
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git rev-parse HEAD
lean --version
lean -DwarningAsError=true "$dir/QuarterEnvelope.lean" | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
for name in ('distant_pair_quarters','envelope_02','envelope_03','envelope_13',
             'no_double_gap','group_budget'):
    full = "RadialUniform517." + name
    pattern = re.escape("'" + full + "'") + r"\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    m = re.search(pattern, s)
    if not m:
        raise SystemExit("missing audit: " + full)
    axioms = {a.strip() for a in (m.group(1) or '').split(',') if a.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(str((full, axioms)))
    print(full, sorted(axioms))
PY
! grep -En '\b(sorry|admit|native_decide)\b' "$dir/QuarterEnvelope.lean"
python3 "$dir/check.py"
python3 -O "$dir/check.py"
