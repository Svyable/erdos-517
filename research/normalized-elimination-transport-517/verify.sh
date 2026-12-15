#!/usr/bin/env bash
set -euo pipefail
dir=research/normalized-elimination-transport-517
python3 "$dir/check.py"
python3 -O "$dir/check.py"
lake env lean -DwarningAsError=true "$dir/NormalizedTransport517.lean" | tee /tmp/normalized-transport-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('/tmp/normalized-transport-axioms.txt').read_text()
names={'step_numerator','product_deficit','first_jet'}
rows=re.findall(r"'NormalizedTransport517\.([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'NormalizedTransport517\.([^']+)' does not depend on any axioms",s)
if {n for n,_ in rows}|set(none)!=names or len(rows)+len(none)!=len(names):
    raise SystemExit(s)
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()} - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(n+': '+a)
print('three named scalar-core axiom audits passed')
PY
