#!/usr/bin/env bash
set -euo pipefail
dir=research/clipped-rank-transport-517
node "$dir/check.js"
lake env lean -DwarningAsError=true "$dir/ClippedRank517.lean" | tee /tmp/clipped-rank-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('/tmp/clipped-rank-axioms.txt').read_text()
names={'split_bound','variance_inversion'}
rows=re.findall(r"'ClippedRank517\.([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'ClippedRank517\.([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=names or len(rows)+len(none)!=len(names):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(n+': '+a)
print('two named scalar-core axiom audits passed')
PY
