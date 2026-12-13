#!/usr/bin/env bash
set -euo pipefail
dir=research/shared-cancellation-boundary-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/SharedCancellation517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/SharedCancellation517.lean" | tee /tmp/shared-cancellation-audit.txt
python3 - <<'PY'
import re
s=open('/tmp/shared-cancellation-audit.txt').read()
expected={'SharedCancellation517.interior_shift','SharedCancellation517.interior_convolution'}
allowed={'propext','Classical.choice','Quot.sound'}
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-allowed),(n,a)
print('PASS named transitive axiom audit')
PY
