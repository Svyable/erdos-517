#!/usr/bin/env bash
set -euo pipefail
dir=research/local-escape-budget-517
python3 "$dir/check.py"
python3 -O "$dir/check.py"
lake env lean -DwarningAsError=true "$dir/LocalEscapeBudget517.lean" | tee /tmp/local-escape-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('/tmp/local-escape-axioms.txt').read_text()
names={'near_factor_cross','far_factor_cross','packet_step','lag_rearrange'}
rows=re.findall(r"'LocalEscapeBudget517\.([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'LocalEscapeBudget517\.([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=names or len(rows)+len(none)!=len(names):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(n+': '+a)
print('four named finite-core axiom audits passed')
PY
