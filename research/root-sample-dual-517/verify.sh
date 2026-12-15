#!/usr/bin/env bash
set -euo pipefail
dir=research/root-sample-dual-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/RootSample517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/RootSample517.lean" | tee /tmp/root-sample-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('/tmp/root-sample-axioms.txt').read_text()
names={'cross_bound','finite_block_cs','geometric_budget','energy_required'}
rows=re.findall(r"'RootSample517\.([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'RootSample517\.([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=names or len(rows)+len(none)!=len(names):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(n+': '+a)
print('four named root-sample scalar audits passed')
PY
