#!/usr/bin/env bash
set -euo pipefail
dir=research/common-tail-blaschke-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/CommonTailBlaschke517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/CommonTailBlaschke517.lean" | tee /tmp/common-tail-blaschke-517.txt
python3 - <<'PY'
import re
s=open('/tmp/common-tail-blaschke-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected={'CommonTailBlaschke517.'+n for n in ('owner_overlap','supported_defect_floor','window_defect_floor','recovery_norm_charge')}
assert {n for n,_ in rows}|set(none)==expected,s
assert len(rows)+len(none)==len(expected),s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
