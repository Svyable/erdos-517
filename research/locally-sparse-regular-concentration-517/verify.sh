#!/usr/bin/env bash
set -euo pipefail
dir=research/locally-sparse-regular-concentration-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/LocallySparseRegularConcentration517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/LocallySparseRegularConcentration517.lean" | tee /tmp/locally-sparse-regular-concentration-517.txt
python3 - <<'PY'
import re
s=open('/tmp/locally-sparse-regular-concentration-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected={'LocallySparseRegularConcentration517.radix_unique','LocallySparseRegularConcentration517.bounded_quotient','LocallySparseRegularConcentration517.support_box'}
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
