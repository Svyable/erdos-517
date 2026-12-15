#!/usr/bin/env bash
set -euo pipefail
dir=research/nested-quotient-zero-defect-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/NestedQuotient517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/NestedQuotient517.lean" | tee /tmp/nested-quotient-517.txt
python3 - <<'PY'
import re
s=open('/tmp/nested-quotient-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)=={'NestedQuotient517.simultaneous_correction','NestedQuotient517.power_has_inverse'},s
assert len(rows)+len(none)==2,s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
