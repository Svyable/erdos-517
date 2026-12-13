#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
git rev-parse HEAD
lake env lean --version
lake env lean -DwarningAsError=true -DautoImplicit=false research/adaptive-log-radius/FiniteMaximal.lean | tee "$tmp"
python3 - "$tmp" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
for short in ('list_square_nonneg','list_square_difference','list_cauchy_square','prefix_square_budget','interval_square_budget'):
    name='Erdos517.AdaptiveLogRadius.'+short
    m=re.search(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",s)
    if m is None:
        if "'"+name+"' does not depend on any axioms" in s:
            print(name, 'axiom-free')
            continue
        raise SystemExit('missing axiom audit: '+name)
    axioms={a.strip() for a in m.group(1).split(',') if a.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(str((name,axioms)))
    print(name, sorted(axioms))
PY
! grep -nE '\b(sorry|admit|native_decide)\b' research/adaptive-log-radius/FiniteMaximal.lean
python3 research/adaptive-log-radius/check.py
python3 -O research/adaptive-log-radius/check.py
