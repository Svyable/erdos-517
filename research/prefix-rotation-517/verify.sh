#!/usr/bin/env bash
set -euo pipefail
d=research/prefix-rotation-517
git rev-parse HEAD
node "$d/check.js"
lake env lean -DwarningAsError=true "$d/PrefixRotation517.lean" | tee /tmp/prefix-rotation-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/prefix-rotation-audit.txt').read()
expected={'PrefixRotation517.weighted_square_bound','PrefixRotation517.inverse_weight_floor'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)==expected
assert all({x.strip() for x in a.split(',') if x.strip()}<=allowed for _,a in rows)
print('PASS named transitive axiom audit')
PY
