#!/usr/bin/env bash
set -euo pipefail
dir=research/confluent-repair-filter-517
git rev-parse HEAD
node "$dir/check.js"
if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/ConfluentRepair517.lean"; then exit 1; fi
lake env lean -DwarningAsError=true "$dir/ConfluentRepair517.lean" | tee /tmp/confluent-repair-517.txt
python3 - <<'PY'
import re
s=open('/tmp/confluent-repair-517.txt').read()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
none=re.findall(r"'([^']+)' does not depend on any axioms",s)
assert {n for n,_ in rows}|set(none)=={'ConfluentRepair517.filter_charge','ConfluentRepair517.square_budget'},s
assert len(rows)+len(none)==2,s
for n,a in rows:
    assert not ({x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}),(n,a)
print('PASS named transitive axiom audit')
PY
