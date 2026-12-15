#!/usr/bin/env bash
set -euo pipefail
dir=research/localized-root-frame-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/LocalizedFrame517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/LocalizedFrame517.lean" | tee /tmp/localized-frame-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('/tmp/localized-frame-axioms.txt').read_text()
names={'square_split','cell_sum_bound','combine_frame','density_frame'}
rows=re.findall(r"'LocalizedFrame517\.([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'LocalizedFrame517\.([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=names or len(rows)+len(none)!=len(names):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(n+': '+a)
print('four named localized-frame scalar audits passed')
PY
